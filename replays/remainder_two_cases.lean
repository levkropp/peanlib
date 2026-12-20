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
s 1
= 2 0
v n0
v n1
= 4 5
imp 3 6
+ 1 4
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 5
+ 14 4
= 15 2
imp 16 10
all 17
imp 18 10
* 2 4
+ 20 5
v n2
= 21 22
imp 23 10
all 24
imp 25 10
imp 26 10
imp 19 27
imp 28 10
imp 13 29
imp 30 10
imp 7 31
imp 32 10
= 4 0
imp 34 10
= 4 1
imp 35 36
imp 33 37
all 38
all 39"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
= 2 5
bot
imp 43 44
all 45
imp 46 44
all 47
= 5 1
= 25 5
imp 50 44
all 51
imp 52 44
imp 49 53
all 54
all 55
v n3
+ 57 1
= 58 17
imp 59 44
all 60
imp 61 44
= 58 5
imp 63 44
all 64
imp 65 44
imp 53 66
imp 62 67
all 68
all 69
all 70
+ 57 5
+ 72 1
= 73 18
imp 74 44
all 75
imp 76 44
imp 77 62
all 78
all 79
all 80
s 17
+ 82 1
= 83 6
imp 84 44
all 85
imp 86 44
imp 53 87
all 88
all 89
= 7 5
imp 91 44
all 92
imp 93 44
imp 94 44
all 95
= 1 0
imp 97 44
s 1
= 5 99
imp 100 44
all 101
imp 102 44
imp 98 103
all 104
imp 49 44
= 83 5
imp 107 44
all 108
imp 109 44
imp 106 110
imp 53 111
all 112
all 113
= 8 17
imp 115 44
all 116
imp 117 44
imp 118 49
imp 53 119
all 120
all 121
imp 87 53
all 123
all 124
s 0
+ 126 1
= 127 6
imp 128 44
all 129
imp 130 44
all 131
= 127 5
imp 133 44
all 134
imp 135 44
= 8 126
imp 137 44
all 138
imp 139 44
hyp
spec 121 1 141
spec 120 126 142
s 126
= 7 144
imp 145 44
all 146
imp 147 44
spec 124 1 141
spec 123 126 149
* 144 1
+ 151 5
= 152 17
imp 153 44
all 154
imp 155 44
imp 156 44
imp 148 157
= 127 144
imp 159 44
all 160
imp 161 44
= 144 0
= 1 5
imp 163 164
imp 158 44
imp 162 166
imp 167 44
imp 165 168
mp 167 141 141
intro 170
intro 171
mp 169 141 172
intro 173
dne 174
spec 131 126 141
mp 162 175 176
mp 148 141 141
intro 178
intro 179
mp 158 177 180
intro 181
dne 182
mp 148 150 183
mp 140 143 184
= 0 1
imp 186 44
imp 187 136
imp 47 188
spec 113 0 141
spec 189 1 190
spec 47 1 141
mp 47 191 192
refl 0
law 194
subst 97 0 1 141 195
mp 97 141 196
intro 197
mp 187 193 198
mp 136 185 199
intro 200
intro 201
gen 202
gen 203
intro 204
imp 47 131
spec 89 0 141
spec 206 1 207
mp 47 208 192
gen 209
mp 132 205 210
intro 211
+ 17 126
+ 213 1
+ 5 126
= 214 215
imp 216 44
all 217
imp 218 44
v n4
+ 220 5
+ 221 1
= 222 18
imp 223 44
all 224
imp 225 44
+ 220 1
= 227 17
imp 228 44
all 229
imp 230 44
imp 226 231
all 232
spec 80 5 141
spec 233 1 234
spec 78 126 235
= 83 215
imp 237 44
all 238
imp 239 44
= 214 82
imp 241 44
all 242
imp 243 44
+ 57 126
+ 245 1
s 57
= 246 247
imp 248 44
all 249
imp 250 44
+ 247 1
= 252 5
imp 253 44
all 254
imp 255 44
= 246 5
imp 257 44
all 258
imp 259 44
imp 256 260
imp 251 261
+ 1 126
+ 220 126
+ 264 1
= 265 17
imp 266 44
all 267
imp 268 44
= 265 5
imp 270 44
all 271
imp 272 44
imp 53 273
imp 269 274
all 275
spec 70 215 141
spec 276 6 277
spec 262 263 278
= 215 6
= 213 1
imp 281 260
spec 55 215 141
spec 282 6 283
+ 126 5
= 1 82
= 82 1
= 25 37
spec 15 5 141
spec 288 126 289
= 1 213
+ 5 0
s 292
+ 17 0
s 294
= 295 99
add0 5
law 297
refl 293
law 299
subst 296 292 5 298 300
addS 5 0
law 302
subst 281 293 6 301 303
refl 215
law 305
subst 291 215 6 304 306
subst 287 215 285 290 307
refl 6
law 309
subst 286 6 285 308 310
subst 281 285 6 311 290
mp 280 284 312
mp 244 279 313
= 7 215
imp 315 44
all 316
imp 317 44
= 252 82
imp 319 44
all 320
imp 321 44
imp 110 256
imp 322 323
s 220
+ 325 1
= 326 17
imp 327 44
all 328
imp 329 44
= 326 5
imp 331 44
all 332
imp 333 44
imp 53 334
imp 330 335
all 336
spec 70 6 141
spec 337 99 338
spec 324 263 339
mp 87 340 141
= 99 263
= 6 1
imp 343 110
spec 55 99 141
spec 344 263 345
= 1 215
spec 15 1 141
spec 14 126 348
refl 263
law 350
subst 347 263 127 349 351
= 215 1
+ 1 0
s 354
= 293 99
add0 1
law 357
refl 355
law 359
subst 356 354 1 358 360
addS 1 0
law 362
subst 353 355 99 361 363
subst 347 263 99 364 351
subst 343 263 127 349 365
subst 343 127 263 352 366
mp 342 346 367
mp 318 341 368
mp 240 314 369
mp 219 236 370
intro 371
gen 372
gen 373
mp 125 212 374
intro 375
= 83 17
imp 377 44
all 378
imp 379 44
spec 95 5 141
= 252 17
imp 382 44
all 383
imp 384 44
imp 53 256
imp 385 386
spec 337 1 338
spec 387 5 388
= 17 1
imp 390 44
imp 391 256
imp 66 392
spec 113 5 141
spec 393 1 394
mp 53 395 141
mp 106 396 141
mp 110 389 397
mp 118 398 141
mp 380 381 399
intro 400
dne 401
intro 402
intro 403
gen 404
gen 405
mp 122 376 406
intro 407
spec 104 1 141
mp 98 409 141
= 326 57
imp 411 44
all 412
imp 413 44
spec 412 1 141
+ 325 5
= 416 1
= 1 57
+ 220 17
= 1 419
refl 72
law 421
subst 420 72 17 141 422
refl 17
law 424
subst 418 17 72 423 425
= 416 227
= 1 17
refl 5
law 429
subst 428 5 99 141 430
+ 1 57
+ 126 432
+ 57 99
+ 220 6
= 1 435
= 435 1
+ 57 127
+ 220 285
= 439 1
+ 126 58
+ 126 221
= 442 127
+ 1 220
= 227 444
spec 15 57 141
spec 445 1 446
refl 441
law 448
subst 443 58 432 447 449
+ 220 127
+ 126 227
= 451 452
v n5
+ 454 8
+ 454 1
+ 5 456
= 455 457
all 458
spec 29 57 141
spec 459 126 460
spec 453 1 461
subst 440 441 433 450 462
= 435 227
refl 434
law 465
subst 464 99 127 366 466
subst 437 438 433 463 467
subst 436 434 433 468 466
+ 126 57
+ 470 1
+ 126 220
+ 472 5
= 473 1
+ 472 1
= 475 452
+ 285 1
+ 126 8
= 477 478
all 479
spec 23 126 141
spec 480 57 481
spec 476 1 482
subst 474 441 433 450 483
= 416 13
= 325 1
spec 445 126 446
= 1 264
= 264 1
+ 57 0
s 490
+ 220 0
s 492
= 493 99
add0 57
law 495
refl 491
law 497
subst 494 490 57 496 498
addS 57 0
law 500
subst 489 491 247 499 501
refl 245
law 503
subst 488 245 247 502 504
subst 486 245 470 487 505
refl 252
law 507
subst 485 247 470 506 508
subst 417 471 433 484 509
subst 417 433 434 469 510
subst 427 99 5 431 511
subst 417 72 17 426 512
mp 382 415 513
intro 514
mp 414 141 515
intro 516
gen 517
mp 102 410 518
intro 519
dne 520
mp 385 141 521
intro 522
= 57 1
= 57 58
refl 1
law 526
subst 164 1 0 141 527
= 1 490
add0 17
law 530
refl 294
law 532
subst 529 294 17 531 533
subst 525 0 1 528 534
subst 524 25 5 141 535
mp 32 141 536
intro 537
dne 538
mp 385 141 539
intro 540
mp 98 523 541
intro 542
dne 543
mp 385 141 544
intro 545
gen 546
mp 52 141 547
intro 548
dne 549
intro 550
intro 551
gen 552
gen 553
mp 114 408 554
intro 555
= 99 0
imp 557 44
= 6 99
imp 559 44
all 560
imp 561 44
imp 558 562
imp 104 563
all 564
= 0 0
imp 566 44
= 0 99
imp 568 44
all 569
imp 570 44
imp 567 571
ind 104
mp 566 141 195
intro 574
dne 575
intro 576
mp 572 573 577
= 99 99
spec 560 1 141
refl 99
law 581
mp 579 580 582
intro 583
intro 584
intro 585
gen 586
mp 565 578 587
mp 105 556 588
intro 589
nz 1
law 591
+ 5 99
= 593 292
+ 1 6
= 595 354
= 6 0
imp 596 597
+ 1 82
= 599 13
= 82 5
imp 600 601
all 602
spec 41 99 141
spec 603 0 604
spec 598 5 605
+ 17 6
= 607 1
+ 82 5
= 609 1
= 1 294
refl 292
law 612
subst 611 292 5 298 613
subst 610 5 292 614 141
+ 126 13
= 1 609
+ 126 17
+ 618 5
= 619 1
+ 126 18
= 621 127
spec 288 1 289
refl 478
law 624
subst 622 8 13 623 625
+ 618 1
+ 126 25
= 627 628
spec 480 5 481
spec 629 1 630
subst 620 478 616 626 631
= 609 13
refl 7
law 634
subst 633 6 285 308 635
subst 610 477 616 632 636
subst 617 7 616 637 635
+ 5 127
+ 17 285
= 640 1
+ 17 127
= 642 628
+ 57 8
+ 5 58
= 644 645
all 646
spec 29 5 141
spec 647 126 648
spec 643 1 649
subst 641 478 616 626 650
= 607 25
refl 593
law 653
subst 652 99 127 366 654
subst 608 639 616 651 655
subst 608 616 7 638 656
subst 608 7 292 615 657
mp 594 606 658
mp 557 592 659
mp 44 141 660
intro 661
gen 662
mp 93 141 663
intro 664
dne 665
intro 666
gen 667
mp 96 590 668
intro 669
spec 320 1 141
+ 247 5
= 672 99
= 1 72
refl 25
law 675
subst 674 25 5 141 676
subst 428 5 25 677 430
= 672 1
+ 126 37
s 25
s 72
= 1 682
= 682 1
+ 37 126
+ 5 57
+ 686 126
= 687 1
+ 1 618
= 639 478
spec 29 1 141
spec 28 126 691
spec 690 17 692
+ 1 213
+ 5 245
= 695 8
= 58 432
spec 15 17 141
spec 697 126 698
refl 694
law 700
subst 696 213 618 699 701
+ 686 1
= 703 645
spec 23 1 141
spec 22 17 705
spec 704 126 706
subst 688 694 689 702 707
subst 688 689 680 693 708
s 37
= 1 687
+ 37 0
s 712
+ 686 0
s 714
= 715 99
add0 37
law 717
refl 713
law 719
subst 716 712 37 718 720
addS 37 0
law 722
subst 688 713 710 721 723
refl 685
law 725
subst 711 685 710 724 726
= 682 99
spec 697 1 698
refl 681
law 730
subst 728 25 37 729 731
subst 684 710 685 727 732
subst 684 685 680 709 733
subst 683 681 680 734 731
+ 470 5
= 736 1
+ 126 72
= 738 127
refl 628
law 740
subst 739 25 37 729 741
= 471 441
spec 480 17 481
spec 743 1 744
subst 737 628 680 742 745
= 672 13
= 247 1
= 1 245
= 245 1
= 491 99
refl 295
law 752
subst 751 294 17 531 753
addS 17 0
law 755
subst 750 295 82 754 756
refl 213
law 758
subst 749 213 82 757 759
subst 748 213 618 699 760
refl 83
law 762
subst 747 82 618 761 763
subst 679 627 680 746 764
subst 679 680 681 735 765
subst 673 25 5 678 766
mp 84 671 767
intro 768
mp 322 141 769
intro 770
gen 771
mp 52 141 772
intro 773
dne 774
intro 775
gen 776
gen 777
mp 90 670 778
intro 779
= 227 57
imp 781 44
all 782
imp 783 44
spec 782 1 141
+ 58 5
= 786 18
= 222 58
= 221 57
imp 788 789
+ 454 17
+ 791 1
= 792 8
= 791 5
imp 793 794
all 795
spec 35 58 141
spec 796 17 797
spec 790 5 798
+ 221 17
= 800 1
+ 1 686
+ 419 5
= 1 803
= 803 1
+ 17 220
+ 806 5
= 807 1
+ 5 432
spec 647 1 648
spec 27 57 810
+ 17 221
= 812 25
refl 645
law 814
subst 813 58 432 447 815
+ 806 1
+ 17 227
= 817 818
= 73 644
all 820
spec 23 5 141
spec 821 57 822
spec 819 1 823
subst 808 645 809 816 824
subst 808 809 802 811 825
= 803 13
spec 445 5 446
refl 73
law 829
subst 827 72 686 828 830
subst 805 703 802 826 831
subst 804 73 802 832 830
+ 432 5
+ 5 220
+ 835 17
= 836 1
+ 1 72
+ 5 419
= 839 8
refl 838
law 841
subst 840 72 686 828 842
+ 835 1
+ 5 227
= 844 845
spec 22 57 705
spec 846 5 847
subst 837 838 802 843 848
= 800 37
refl 786
law 851
subst 850 58 432 447 852
subst 801 834 802 849 853
subst 801 802 73 833 854
subst 801 73 18 141 855
mp 787 799 856
mp 59 785 857
intro 858
mp 784 141 859
intro 860
gen 861
mp 76 141 862
intro 863
dne 864
intro 865
gen 866
gen 867
gen 868
mp 81 780 869
intro 870
= 456 57
imp 872 44
all 873
imp 874 44
+ 220 8
= 876 17
spec 873 8 141
+ 454 18
= 879 1
= 1 221
refl 58
law 882
subst 881 58 17 141 883
subst 418 17 58 884 425
= 879 13
= 1 220
= 1 791
refl 221
law 889
subst 888 221 57 141 890
refl 57
law 892
subst 887 57 221 891 893
+ 1 835
+ 791 5
= 1 896
= 896 1
+ 17 454
+ 899 5
= 900 1
+ 5 444
spec 27 220 810
+ 454 5
+ 17 904
= 905 25
+ 1 454
= 456 907
spec 15 220 141
spec 908 1 909
refl 845
law 911
subst 906 227 444 910 912
+ 899 1
+ 17 456
= 914 915
spec 821 220 822
spec 916 1 917
subst 901 845 902 913 918
subst 901 902 895 903 919
= 896 13
spec 908 5 909
refl 222
law 923
subst 921 221 835 922 924
subst 898 844 895 920 925
subst 897 222 895 926 924
+ 220 13
+ 5 17
+ 454 929
= 930 1
+ 1 221
+ 5 791
= 933 8
refl 932
law 935
subst 934 221 835 922 936
v n6
+ 938 8
+ 938 1
+ 5 940
= 939 941
all 942
spec 29 220 141
spec 943 1 944
spec 458 5 945
subst 931 932 895 937 946
= 879 456
refl 876
law 949
subst 948 8 13 623 950
subst 880 928 895 947 951
subst 880 895 222 927 952
subst 886 221 57 894 953
subst 880 58 17 885 954
mp 877 878 955
intro 956
mp 875 141 957
intro 958
gen 959
mp 61 141 960
intro 961
dne 962
mp 231 141 963
intro 964
gen 965
mp 61 141 966
intro 967
dne 968
intro 969
intro 970
gen 971
gen 972
gen 973
mp 71 871 974
intro 975
= 292 1
spec 51 0 141
= 294 1
subst 979 5 1 141 298
mp 977 978 980
intro 981
intro 982
gen 983
gen 984
mp 56 976 985
intro 986
spec 45 1 141
spec 3 1 141
mp 3 988 989
intro 990
gen 991
mp 48 987 992
intro 993
= 58 25
= 57 17
imp 995 996
= 227 8
= 220 5
imp 998 999
all 1000
spec 35 17 141
spec 1001 5 1002
spec 997 1 1003
= 72 1
= 686 1
spec 14 5 348
subst 1006 13 8 1007 141
subst 1005 37 8 1008 729
mp 31 1004 1009
intro 1010
gen 1011
gen 1012
gen 1013
mp 42 994 1014
intro 1015
+ 17 99
= 1017 593
imp 1018 32
imp 33 1019
all 1020
= 292 354
imp 1022 49
ind 33
subst 979 354 1 358 141
subst 390 292 1 1025 614
intro 1026
mp 1023 1024 1027
= 681 9
inj 25 8
law 1030
+ 57 6
= 1032 1
addS 5 1
law 1034
subst 1033 593 9 1035 141
= 1 1032
addS 17 1
law 1038
refl 1017
law 1040
subst 1037 1017 681 1039 1041
subst 684 1017 9 1036 1042
mp 1029 1031 1043
mp 31 141 1044
intro 1045
intro 1046
gen 1047
mp 1021 1028 1048
gen 1049
gen 1050
mp 36 1016 1051
intro 1052
+ 57 18
= 1054 1
+ 57 17
+ 1056 5
= 1057 1
+ 929 1
+ 17 57
+ 1060 1
+ 17 58
= 1061 1062
spec 821 17 822
spec 1063 1 1064
= 1057 13
spec 697 5 698
refl 19
law 1068
subst 1066 18 929 1067 1069
subst 1058 1059 26 1065 1070
= 1 1057
+ 1056 1
+ 57 25
= 1073 1074
= 222 876
all 1076
spec 23 17 141
spec 1077 5 1078
spec 1075 1 1079
subst 1072 19 20 1080 1069
subst 1055 19 26 1071 1081
gen 1082
gen 1083
gen 1084
mp 30 1053 1085
intro 1086
+ 18 99
+ 17 593
= 1088 1089
imp 21 1090
all 1091
+ 8 0
+ 5 354
= 1093 1094
ind 21
+ 18 0
= 1097 1
= 18 25
= 1 292
refl 354
law 1101
subst 1100 354 1 358 1102
refl 8
law 1104
subst 1099 1 354 1103 1105
add0 8
law 1107
subst 1098 8 1094 1106 1108
mp 1095 1096 1109
+ 1056 6
= 1111 1
s 19
s 1057
= 1114 1
s 20
s 1054
= 1117 1
+ 17 9
s 18
+ 57 1120
= 1121 58
= 1 607
subst 1123 593 9 1035 654
refl 1119
law 1125
subst 1122 9 593 1124 1126
= 1 1121
addS 17 8
law 1129
subst 1128 1119 1116 1130 1126
subst 1118 1119 1089 1127 1131
= 1114 99
refl 1113
law 1134
subst 1133 19 20 141 1135
subst 1115 1116 1089 1132 1136
addS 18 1
law 1138
subst 1112 1113 1089 1137 1139
intro 1140
gen 1141
mp 1092 1110 1142
gen 1143
gen 1144
mp 24 1087 1145
intro 1146
+ 99 5
= 593 1148
imp 14 1149
all 1150
= 354 2
ind 14
+ 0 5
= 1 1154
refl 2
law 1156
subst 1155 2 1 989 1157
subst 977 1 2 1158 358
mp 1152 1153 1159
= 1120 1
s 13
+ 6 17
= 1 1163
spec 11 1 141
spec 10 5 1165
refl 1148
law 1167
subst 1164 1148 1162 1166 1168
= 1120 99
refl 9
law 1171
subst 1170 8 13 141 1172
subst 1161 1162 1148 1169 1173
subst 608 9 1148 1174 1035
intro 1175
gen 1176
mp 1151 1160 1177
gen 1178
mp 16 1147 1179
intro 1180
+ 6 99
s 593
= 1182 1183
imp 10 1184
all 1185
+ 99 0
= 1187 355
ind 10
+ 6 0
= 1190 1
subst 559 1 354 1103 582
add0 99
law 1193
subst 1191 99 355 1192 1194
mp 1188 1189 1195
+ 82 6
= 1197 1
s 7
s 609
= 1200 1
s 9
s 1120
= 1203 99
refl 1202
law 1205
subst 1204 9 593 1124 1206
= 1200 99
refl 1199
law 1209
subst 1208 7 9 141 1210
subst 1201 1202 1183 1207 1211
addS 6 1
law 1213
subst 1198 1199 1183 1212 1214
intro 1215
gen 1216
mp 1186 1196 1217
gen 1218
mp 12 1181 1219
intro 1220
+ 0 99
= 1222 99
imp 3 1223
all 1224
+ 0 0
= 1226 0
ind 3
add0 0
law 1229
mp 1227 1228 1230
+ 0 6
= 1232 1
s 2
s 1154
= 1235 99
refl 1234
law 1237
subst 1236 2 1 141 1238
addS 0 1
law 1240
subst 1233 1234 99 1239 1241
intro 1242
gen 1243
mp 1225 1231 1244
mp 4 1221 1245"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((n1 = 0) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n2 : Nat, ((((Nat.succ (Nat.succ 0)) * n2) + n1) = n0))))) → (((n1 = 0) → False) → (n1 = (Nat.succ 0)))))) :=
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
