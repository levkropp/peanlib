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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
v n2
+ 4 12
= 11 13
= 12 0
= 2 0
imp 15 16
+ 11 2
v n4
= 18 19
imp 20 6
all 21
imp 22 6
* 4 10
+ 24 2
= 25 12
imp 26 6
imp 23 27
imp 28 6
imp 29 6
all 30
imp 31 6
imp 9 32
imp 33 6
imp 17 34
imp 35 6
+ 19 2
= 37 24
imp 38 6
all 39
imp 40 6
imp 36 41
imp 14 42
imp 9 43
all 44
all 45
all 46
all 47"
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
* 0 1
= 42 0
all 43
s 0
* 1 45
= 46 1
all 47
* 6 1
* 5 1
+ 50 1
= 49 51
all 52
all 53
* 1 5
= 50 55
all 56
all 57
* 17 8
* 17 5
* 17 1
+ 60 61
= 59 62
all 63
all 64
all 65
= 8 5
bot
imp 67 68
all 69
imp 70 68
all 71
= 5 1
= 25 5
imp 74 68
all 75
imp 76 68
imp 73 77
all 78
all 79
v n3
+ 81 1
= 82 17
imp 83 68
all 84
imp 85 68
= 82 5
imp 87 68
all 88
imp 89 68
imp 77 90
imp 86 91
all 92
all 93
all 94
v n4
+ 96 1
= 97 81
imp 98 68
all 99
imp 100 68
+ 96 17
+ 102 1
+ 81 5
= 103 104
imp 105 68
all 106
imp 107 68
imp 77 108
imp 101 109
all 110
all 111
all 112
all 113
+ 104 1
= 115 18
imp 116 68
all 117
imp 118 68
imp 119 86
all 120
all 121
all 122
s 96
+ 124 1
= 125 81
imp 126 68
all 127
imp 128 68
s 102
+ 130 1
= 131 104
imp 132 68
all 133
imp 134 68
imp 77 135
imp 129 136
all 137
all 138
all 139
all 140
+ 45 1
= 142 17
imp 143 68
all 144
imp 145 68
= 5 0
= 1 0
imp 147 148
= 7 81
imp 150 68
all 151
imp 152 68
+ 60 1
= 154 81
imp 155 68
imp 153 156
imp 157 68
imp 158 68
all 159
imp 160 68
imp 146 161
imp 162 68
imp 149 163
imp 164 68
s 81
+ 166 1
* 17 6
= 167 168
imp 169 68
all 170
imp 171 68
imp 165 172
imp 146 173
all 174
all 175
all 176
+ 96 81
+ 178 1
* 81 5
+ 180 81
= 179 181
imp 182 68
all 183
imp 184 68
v n5
+ 186 5
+ 187 1
* 96 17
+ 189 5
= 188 190
imp 191 68
all 192
imp 193 68
+ 186 1
= 195 189
imp 196 68
all 197
imp 198 68
imp 194 199
v n6
+ 201 5
+ 202 1
= 203 18
imp 204 68
all 205
imp 206 68
+ 201 1
= 208 17
imp 209 68
all 210
imp 211 68
imp 207 212
all 213
hyp
spec 122 81 215
spec 214 61 216
spec 200 17 217
s 17
+ 219 1
= 220 181
imp 221 68
all 222
imp 223 68
= 179 219
imp 225 68
all 226
imp 227 68
+ 186 96
+ 229 1
= 230 166
imp 231 68
all 232
imp 233 68
= 167 5
imp 235 68
all 236
imp 237 68
= 230 5
imp 239 68
all 240
imp 241 68
imp 238 242
imp 234 243
+ 61 17
+ 201 186
+ 246 1
= 247 17
imp 248 68
all 249
imp 250 68
= 247 5
imp 252 68
all 253
imp 254 68
imp 77 255
imp 251 256
all 257
+ 81 17
spec 94 259 215
spec 258 6 260
spec 244 245 261
= 259 6
= 178 1
imp 264 242
spec 79 259 215
spec 265 6 266
= 1 219
refl 6
law 269
subst 268 6 259 215 270
mp 263 267 271
mp 228 262 272
* 81 6
+ 274 1
= 275 181
imp 276 68
all 277
imp 278 68
= 220 274
imp 280 68
all 281
imp 282 68
* 96 219
= 167 284
imp 285 68
all 286
imp 287 68
+ 284 1
= 289 5
imp 290 68
all 291
imp 292 68
imp 293 238
imp 288 294
= 125 17
imp 296 68
all 297
imp 298 68
= 125 5
imp 300 68
all 301
imp 302 68
imp 77 303
imp 299 304
all 305
s 1
* 17 307
spec 94 6 215
spec 306 308 309
spec 295 245 310
= 17 0
imp 312 148
= 142 81
imp 314 68
all 315
imp 316 68
= 7 96
imp 318 68
all 319
imp 320 68
+ 180 1
= 322 17
imp 323 68
imp 321 324
imp 325 68
imp 326 68
all 327
imp 328 68
imp 317 329
imp 330 68
imp 313 331
imp 332 68
= 142 96
imp 334 68
all 335
imp 336 68
= 81 0
imp 338 148
= 7 186
imp 340 68
all 341
imp 342 68
* 96 5
+ 344 1
= 345 81
imp 346 68
imp 343 347
imp 348 68
imp 349 68
all 350
imp 351 68
imp 337 352
imp 353 68
imp 339 354
imp 355 68
* 96 6
= 167 357
imp 358 68
all 359
imp 360 68
imp 356 361
imp 337 362
= 154 96
imp 364 68
imp 153 365
imp 366 68
imp 367 68
all 368
imp 369 68
imp 146 370
imp 371 68
imp 149 372
imp 373 68
= 125 168
imp 375 68
all 376
imp 377 68
imp 374 378
imp 146 379
all 380
spec 176 5 215
spec 381 17 382
spec 363 1 383
mp 317 384 215
mp 333 385 215
mp 283 311 386
= 308 245
= 274 1
imp 389 293
spec 79 308 215
spec 390 245 391
* 1 17
+ 393 17
= 1 181
+ 1 81
= 181 396
* 81 1
* 1 81
= 398 399
spec 57 17 215
spec 400 1 401
refl 245
law 403
subst 397 61 393 402 404
subst 395 245 394 405 404
* 17 142
+ 45 5
* 81 408
= 409 1
+ 17 393
= 82 396
spec 15 17 215
spec 412 393 413
* 17 45
+ 415 61
* 81 45
+ 417 180
= 418 1
+ 17 61
+ 81 180
= 421 82
refl 420
law 423
subst 422 61 393 402 424
+ 1 180
= 418 426
spec 47 17 215
refl 416
law 429
subst 427 415 17 428 430
subst 419 420 411 425 431
* 81 142
+ 417 398
= 433 434
* 96 8
* 96 1
+ 344 437
= 436 438
all 439
spec 65 17 215
spec 440 45 441
spec 435 1 442
subst 410 416 411 432 443
subst 410 411 394 414 444
= 274 398
= 6 1
+ 1 45
spec 15 1 215
spec 14 45 449
+ 5 45
= 1 451
= 451 1
+ 1 0
s 454
+ 5 0
s 456
= 457 307
add0 1
law 459
refl 455
law 461
subst 458 454 1 460 462
addS 1 0
law 464
subst 453 455 307 463 465
refl 448
law 467
subst 452 448 307 466 468
subst 447 448 142 450 469
refl 308
law 471
subst 446 307 142 470 472
subst 389 407 394 445 473
subst 389 394 245 406 474
mp 388 392 475
mp 279 387 476
mp 224 273 477
mp 185 218 478
intro 479
intro 480
intro 481
gen 482
gen 483
gen 484
gen 485
intro 486
mp 162 215 215
intro 488
intro 489
mp 164 215 490
intro 491
dne 492
mp 146 493 215
* 81 219
= 125 495
imp 496 68
all 497
imp 498 68
* 81 17
+ 5 500
s 501
+ 502 1
= 503 495
imp 504 68
all 505
imp 506 68
= 125 502
imp 508 68
all 509
imp 510 68
s 186
+ 512 1
* 96 81
+ 17 514
s 515
= 513 516
imp 517 68
all 518
imp 519 68
+ 516 1
= 521 5
imp 522 68
all 523
imp 524 68
= 513 5
imp 526 68
all 527
imp 528 68
imp 525 529
imp 520 530
s 201
+ 532 1
= 533 17
imp 534 68
all 535
imp 536 68
= 533 5
imp 538 68
all 539
imp 540 68
imp 77 541
imp 537 542
all 543
+ 1 60
s 545
spec 94 166 215
spec 544 546 547
spec 531 168 548
= 166 546
= 124 1
imp 551 529
spec 79 166 215
spec 552 546 553
= 124 307
= 96 1
+ 500 5
= 557 1
* 5 17
+ 1 559
= 1 501
= 501 8
spec 400 5 401
refl 545
law 564
subst 562 60 559 563 565
subst 561 545 560 566 565
+ 559 1
* 17 81
+ 569 1
+ 1 569
= 570 571
spec 15 559 215
spec 572 1 573
= 557 13
refl 154
law 576
subst 575 60 559 563 577
subst 558 568 560 574 578
subst 558 560 545 567 579
= 1 557
subst 581 154 81 215 577
subst 556 154 545 580 582
refl 166
law 584
subst 555 81 545 583 585
mp 550 554 586
mp 511 549 587
+ 81 500
+ 589 1
= 590 495
imp 591 68
all 592
imp 593 68
= 503 589
imp 595 68
all 596
imp 597 68
+ 96 514
= 521 599
imp 600 68
all 601
imp 602 68
+ 599 1
= 604 5
imp 605 68
all 606
imp 607 68
imp 608 525
imp 603 609
* 186 96
+ 81 611
s 612
+ 613 1
= 614 17
imp 615 68
all 616
imp 617 68
= 614 5
imp 619 68
all 620
imp 621 68
imp 77 622
imp 618 623
all 624
+ 17 60
spec 94 546 215
spec 625 626 627
spec 610 168 628
+ 500 1
= 630 500
imp 631 68
all 632
imp 633 68
= 220 96
imp 635 68
all 636
imp 637 68
+ 514 1
= 639 5
imp 640 68
all 641
imp 642 68
+ 96 5
= 521 644
imp 645 68
all 646
imp 647 68
imp 643 648
imp 638 649
= 167 186
imp 651 68
all 652
imp 653 68
s 259
+ 655 1
= 656 187
imp 657 68
all 658
imp 659 68
imp 77 660
imp 654 661
all 662
spec 140 1 215
spec 139 17 664
spec 663 60 665
spec 650 60 666
mp 153 667 215
spec 71 60 215
mp 634 668 669
mp 598 629 670
= 626 168
= 589 1
imp 673 608
spec 79 626 215
spec 674 168 675
+ 559 17
= 1 495
= 495 1
* 17 408
+ 45 17
* 81 681
= 682 1
+ 17 559
spec 412 559 413
+ 415 60
+ 417 500
= 687 1
= 589 82
refl 626
law 690
subst 689 60 559 563 691
+ 1 500
= 687 693
refl 686
law 695
subst 694 415 17 428 696
subst 688 626 684 692 697
spec 435 5 442
subst 683 686 684 698 699
subst 683 684 677 685 700
= 495 398
= 219 1
+ 1 17
= 25 704
spec 15 5 215
spec 705 45 706
+ 17 45
= 1 708
= 708 1
+ 17 0
s 711
= 712 307
add0 5
law 714
refl 457
law 716
subst 713 456 5 715 717
addS 5 0
law 719
subst 710 457 6 718 720
refl 451
law 722
subst 709 451 6 721 723
subst 703 451 408 707 724
refl 168
law 726
subst 702 6 408 725 727
subst 679 680 677 701 728
subst 678 168 677 729 727
subst 673 684 677 685 692
subst 673 677 168 730 731
mp 672 676 732
mp 594 671 733
mp 507 588 734
intro 735
mp 155 215 215
intro 737
intro 738
mp 157 215 739
intro 740
dne 741
mp 155 736 742
intro 743
mp 153 215 215
intro 745
intro 746
mp 157 215 747
intro 748
dne 749
mp 153 744 750
intro 751
mp 158 752 215
mp 499 215 753
intro 754
gen 755
mp 160 494 756
intro 757
dne 758
intro 759
intro 760
gen 761
gen 762
gen 763
mp 177 487 764
intro 765
+ 124 17
+ 767 1
= 768 104
imp 769 68
all 770
imp 771 68
= 131 767
imp 773 68
all 774
imp 775 68
+ 186 81
s 777
+ 778 1
+ 512 81
= 779 780
imp 781 68
all 782
imp 783 68
+ 780 1
= 785 5
imp 786 68
all 787
imp 788 68
= 779 5
imp 790 68
all 791
imp 792 68
imp 789 793
imp 784 794
+ 201 96
s 796
+ 797 1
= 798 17
imp 799 68
all 800
imp 801 68
= 798 5
imp 803 68
all 804
imp 805 68
imp 77 806
imp 802 807
all 808
+ 166 5
s 104
spec 94 811 215
spec 809 810 812
spec 795 25 813
= 811 810
= 130 1
imp 816 793
spec 79 811 215
spec 817 810 818
= 1 767
s 97
= 125 821
spec 11 81 215
spec 822 5 823
refl 810
law 825
subst 820 810 811 824 826
mp 815 819 827
mp 776 814 828
= 513 96
imp 830 68
all 831
imp 832 68
= 785 644
imp 834 68
all 835
imp 836 68
imp 90 837
imp 833 838
= 533 186
imp 840 68
all 841
imp 842 68
+ 532 17
+ 844 1
= 845 187
imp 846 68
all 847
imp 848 68
imp 77 849
imp 843 850
all 851
v n7
s 853
+ 854 1
= 855 81
imp 856 68
all 857
imp 858 68
+ 854 17
+ 860 1
= 861 104
imp 862 68
all 863
imp 864 68
imp 77 865
imp 859 866
all 867
all 868
spec 113 166 215
spec 869 17 870
spec 852 5 871
spec 839 1 872
mp 129 873 215
mp 77 874 215
mp 772 829 875
intro 876
intro 877
gen 878
gen 879
gen 880
gen 881
mp 141 766 882
intro 883
spec 99 1 215
+ 82 5
= 886 18
+ 644 1
= 888 82
= 644 81
imp 889 890
+ 186 17
+ 892 1
= 893 8
= 892 5
imp 894 895
all 896
spec 40 82 215
spec 897 17 898
spec 891 5 899
+ 644 17
= 901 1
+ 5 81
+ 1 903
+ 102 5
= 1 905
= 905 1
+ 903 1
+ 17 96
+ 909 5
= 910 1
+ 5 396
+ 81 8
+ 5 82
= 913 914
all 915
spec 34 5 215
spec 916 1 917
spec 32 81 918
+ 17 644
= 920 25
+ 1 96
= 97 922
spec 15 81 215
spec 923 1 924
refl 914
law 926
subst 921 82 396 925 927
+ 909 1
+ 17 97
= 929 930
= 115 913
all 932
spec 23 5 215
spec 933 81 934
spec 931 1 935
subst 911 914 912 928 936
subst 911 912 904 919 937
= 905 13
spec 923 5 924
refl 115
law 941
subst 939 104 903 940 942
subst 907 908 904 938 943
subst 906 115 904 944 942
+ 396 5
+ 5 96
+ 947 17
= 948 1
+ 1 104
+ 5 102
= 951 8
refl 950
law 953
subst 952 104 903 940 954
+ 947 1
+ 5 97
= 956 957
spec 23 1 215
spec 22 81 959
spec 958 5 960
subst 949 950 904 955 961
= 901 704
refl 886
law 964
subst 963 82 396 925 965
subst 902 946 904 962 966
subst 902 904 115 945 967
subst 902 115 18 215 968
mp 887 900 969
mp 83 885 970
intro 971
mp 101 215 972
intro 973
gen 974
mp 118 215 975
intro 976
dne 977
intro 978
gen 979
gen 980
gen 981
mp 123 884 982
intro 983
+ 777 1
= 985 102
imp 986 68
all 987
imp 988 68
+ 796 1
= 990 777
imp 991 68
all 992
imp 993 68
+ 777 8
= 995 102
spec 992 8 215
+ 796 18
= 998 396
= 1 186
+ 201 17
= 1 1001
refl 187
law 1003
subst 1002 187 96 215 1004
refl 96
law 1006
subst 1000 96 187 1005 1007
+ 1001 1
= 998 1009
= 1 81
= 1 644
refl 82
law 1013
subst 1012 82 17 215 1014
refl 17
law 1016
subst 1011 17 82 1015 1017
= 998 1
+ 81 186
+ 5 1020
+ 1 1021
+ 187 82
+ 1001 644
= 1 1024
= 1024 1
+ 5 186
+ 1027 396
+ 17 201
+ 1029 947
= 1030 1
+ 1 1020
+ 5 1032
spec 32 1020 918
+ 186 396
+ 5 1035
+ 201 947
+ 17 1037
= 1038 25
= 1037 1
+ 1 777
+ 5 796
= 1042 8
+ 1 201
= 208 1044
spec 15 186 215
spec 1045 81 1046
refl 1041
law 1048
subst 1043 777 1020 1047 1049
+ 201 8
+ 5 208
= 1051 1052
+ 853 8
+ 853 1
+ 5 1055
= 1054 1056
all 1057
spec 34 186 215
spec 1058 1 1059
spec 1053 81 1060
subst 1040 1041 1032 1050 1061
refl 1036
law 1063
subst 1039 1035 1032 1062 1064
+ 1029 1
+ 17 208
= 1066 1067
spec 933 186 934
spec 1068 396 1069
subst 1031 1036 1033 1065 1070
subst 1031 1033 1022 1034 1071
+ 1027 82
+ 1029 644
= 1074 1066
refl 1073
law 1076
subst 1075 82 396 925 1077
+ 1 644
= 1024 1079
spec 1045 5 1046
refl 1023
law 1082
subst 1080 187 1027 1081 1083
subst 1026 1073 1028 1078 1084
subst 1026 1028 1022 1072 1085
subst 1025 1023 1022 1086 1083
+ 1020 13
+ 96 201
+ 5 17
+ 1089 1090
= 1091 1
+ 1 1027
+ 81 1093
+ 5 1029
+ 96 1095
= 1096 1
+ 81 1027
+ 1 1098
+ 96 1029
+ 5 1100
= 1101 8
+ 96 25
= 1103 930
+ 186 8
+ 5 195
= 1105 1106
all 1107
spec 34 81 215
spec 1108 5 1109
spec 1104 186 1110
refl 1099
law 1112
subst 1102 1098 1021 1111 1113
+ 96 8
= 1115 957
spec 1108 1 1109
spec 1116 1027 1117
subst 1097 1099 1022 1114 1118
+ 186 13
+ 81 1120
+ 201 1090
+ 96 1122
= 1123 97
= 1122 1
+ 1 187
+ 5 1001
= 1127 8
refl 1126
law 1129
subst 1128 187 1027 1081 1130
spec 1053 5 1060
subst 1125 1126 1093 1131 1132
refl 1121
law 1134
subst 1124 1120 1093 1133 1135
+ 1089 1
+ 96 208
= 1137 1138
= 188 1105
all 1140
spec 23 81 215
spec 1141 186 1142
spec 1139 13 1143
subst 1092 1121 1094 1136 1144
subst 1092 1094 1022 1119 1145
+ 1020 8
+ 1089 18
= 1148 1137
spec 705 1 706
refl 1147
law 1151
subst 1149 8 13 1150 1152
+ 1 18
= 998 1154
refl 995
law 1156
subst 1155 777 1020 1047 1157
subst 1019 1147 1088 1153 1158
subst 1019 1088 1022 1146 1159
subst 1019 1022 1023 1087 1160
subst 1010 82 17 1018 1161
subst 999 187 96 1008 1162
mp 996 997 1163
intro 1164
mp 994 215 1165
intro 1166
gen 1167
mp 85 215 1168
intro 1169
dne 1170
mp 989 215 1171
intro 1172
gen 1173
mp 100 215 1174
intro 1175
dne 1176
intro 1177
intro 1178
gen 1179
gen 1180
gen 1181
gen 1182
mp 114 984 1183
intro 1184
= 97 17
imp 1186 68
all 1187
imp 1188 68
= 195 81
imp 1190 68
all 1191
imp 1192 68
= 1115 17
spec 1191 8 215
+ 186 18
= 1196 1
= 1196 13
= 1 96
= 1 892
refl 644
law 1201
subst 1200 644 81 215 1202
refl 81
law 1204
subst 1199 81 644 1203 1205
+ 1 947
+ 892 5
= 1 1208
= 1208 1
+ 17 186
+ 1211 5
= 1212 1
+ 5 922
spec 32 96 918
+ 17 187
= 1216 25
+ 1 186
= 195 1218
spec 15 96 215
spec 1219 1 1220
refl 957
law 1222
subst 1217 97 922 1221 1223
+ 1211 1
+ 17 195
= 1225 1226
spec 933 96 934
spec 1227 1 1228
subst 1213 957 1214 1224 1229
subst 1213 1214 1207 1215 1230
= 1208 13
spec 1219 5 1220
refl 888
law 1234
subst 1232 644 947 1233 1235
subst 1210 956 1207 1231 1236
subst 1209 888 1207 1237 1235
+ 96 13
+ 186 1090
= 1240 1
+ 5 892
= 1242 8
refl 1079
law 1244
subst 1243 644 947 1233 1245
all 1053
spec 34 96 215
spec 1247 1 1248
spec 1107 5 1249
subst 1241 1079 1207 1246 1250
= 1196 195
refl 1115
law 1253
subst 1252 8 13 1150 1254
subst 1197 1239 1207 1251 1255
subst 1197 1207 888 1238 1256
subst 1198 644 81 1206 1257
subst 1197 82 17 1018 1258
mp 1194 1195 1259
intro 1260
mp 1193 215 1261
intro 1262
gen 1263
mp 85 215 1264
intro 1265
dne 1266
mp 1189 215 1267
intro 1268
gen 1269
mp 85 215 1270
intro 1271
dne 1272
intro 1273
intro 1274
gen 1275
gen 1276
gen 1277
mp 95 1185 1278
intro 1279
= 456 1
spec 75 0 215
= 711 1
subst 1283 5 1 215 715
mp 1281 1282 1284
intro 1285
intro 1286
gen 1287
gen 1288
mp 80 1280 1289
intro 1290
= 454 1
spec 69 0 215
mp 1292 1293 460
intro 1294
gen 1295
mp 72 1291 1296
intro 1297
+ 5 307
* 17 1299
+ 60 308
= 1300 1301
imp 63 1302
all 1303
* 5 454
* 5 0
+ 50 1306
= 1305 1307
ind 63
* 17 456
= 1310 1
= 60 1
+ 50 0
+ 60 0
= 1314 154
* 17 0
= 1 1316
mul0 5
law 1318
refl 1306
law 1320
subst 1317 1306 0 1319 1321
refl 1313
law 1323
subst 1315 0 1306 1322 1324
= 1 1314
add0 50
law 1327
subst 1326 1313 50 1328 1324
subst 1312 1313 1307 1325 1329
= 1310 61
refl 1305
law 1332
subst 1331 454 1 460 1333
subst 1311 50 1307 1330 1334
mp 1308 1309 1335
+ 17 6
* 81 1337
= 1338 1
* 17 9
s 18
* 81 1341
= 1342 1
+ 59 17
* 81 18
+ 1345 81
= 1346 1
+ 62 17
+ 500 180
+ 1349 81
= 1350 1
+ 60 245
+ 500 181
= 1353 630
= 1 274
mulS 17 1
law 1356
subst 1355 308 245 1357 472
refl 1352
law 1359
subst 1354 245 308 1358 1360
+ 1349 1
+ 500 322
= 1362 1363
+ 514 5
+ 1365 1
+ 514 8
= 1366 1367
all 1368
spec 23 60 215
spec 1369 61 1370
spec 1364 17 1371
subst 1351 1352 1301 1361 1372
= 1346 396
refl 1344
law 1375
subst 1374 59 62 215 1376
subst 1347 1348 1301 1373 1377
mulS 17 8
law 1379
subst 1343 1344 1301 1378 1380
= 1338 398
addS 5 1
law 1383
refl 1300
law 1385
subst 1382 1299 9 1384 1386
subst 1339 1340 1301 1381 1387
intro 1388
gen 1389
mp 1304 1336 1390
gen 1391
gen 1392
mp 66 1298 1393
intro 1394
* 5 307
* 307 5
= 1396 1397
imp 56 1398
all 1399
* 1 0
= 1401 42
ind 56
= 1306 1
* 0 5
= 1 1405
spec 43 1 215
refl 42
law 1408
subst 1406 42 0 1407 1409
mul0 1
law 1411
subst 1404 0 42 1410 1412
mp 1402 1403 1413
= 168 1
+ 50 5
+ 60 17
= 1417 1
+ 55 5
* 6 17
= 1 1420
spec 53 1 215
spec 52 5 1422
refl 1397
law 1424
subst 1421 1397 1419 1423 1425
= 1417 704
refl 1416
law 1428
subst 1427 50 55 215 1429
subst 1418 1419 1397 1426 1430
mulS 5 1
law 1432
subst 1415 1416 1397 1431 1433
intro 1434
gen 1435
mp 1400 1414 1436
gen 1437
mp 58 1395 1438
intro 1439
* 6 307
+ 1396 307
= 1441 1442
imp 52 1443
all 1444
* 307 0
+ 1401 0
= 1446 1447
ind 52
* 6 0
= 1450 1
= 0 1
+ 1306 0
= 1 1453
add0 1401
law 1455
refl 1447
law 1457
subst 1454 1447 1401 1456 1458
= 1 1306
refl 1401
law 1461
subst 1460 1401 0 1412 1462
subst 1452 1401 1447 1459 1463
mul0 307
law 1465
subst 1451 0 1447 1464 1466
mp 1448 1449 1467
* 219 6
= 1469 1
+ 49 6
* 219 5
+ 1472 219
= 1473 1
+ 51 6
+ 60 5
+ 1476 219
= 1477 1
+ 51 5
s 1479
+ 1476 17
s 1481
= 1482 1
+ 1416 1
s 1484
+ 1417 5
s 1486
= 1487 1
+ 1416 307
+ 1417 6
+ 1 6
= 1490 1491
= 1 168
refl 1396
law 1494
subst 1493 1396 1416 1433 1495
refl 1489
law 1497
subst 1492 1416 1396 1496 1498
= 1 1490
addS 1416 1
law 1501
subst 1500 1489 1485 1502 1498
subst 1488 1489 1442 1499 1503
= 1482 307
+ 1476 1
+ 154 5
= 1506 1507
+ 557 1
+ 630 5
= 1509 1510
all 1511
spec 29 50 215
spec 1512 1 1513
spec 1508 5 1514
refl 1480
law 1516
subst 1505 1479 1484 1515 1517
subst 1483 1485 1442 1504 1518
addS 51 5
law 1520
subst 1478 1480 1442 1519 1521
+ 1 219
= 1473 1523
refl 1471
law 1525
subst 1524 49 51 215 1526
subst 1474 1475 1442 1522 1527
mulS 6 1
law 1529
subst 1470 1471 1442 1528 1530
intro 1531
gen 1532
mp 1445 1468 1533
gen 1534
mp 54 1440 1535
intro 1536
* 5 45
= 1538 1
+ 1401 1
+ 1306 5
= 1541 1
spec 3 1 215
= 1541 13
refl 1540
law 1545
subst 1544 1401 0 1412 1546
subst 1542 2 1 1543 1547
mulS 1 0
law 1549
subst 1539 1540 1 1548 1550
gen 1551
mp 48 1537 1552
intro 1553
* 0 307
= 1555 0
imp 43 1556
all 1557
* 0 0
= 1559 0
ind 43
mul0 0
law 1562
mp 1560 1561 1563
* 0 6
= 1565 1
+ 42 0
+ 1405 0
= 1568 1
add0 42
law 1570
subst 1569 42 0 215 1571
mulS 0 1
law 1573
subst 1566 1567 0 1572 1574
intro 1575
gen 1576
mp 1558 1564 1577
mp 44 1554 1578
intro 1579
+ 17 307
= 1581 1299
imp 1582 37
imp 38 1583
all 1584
= 456 454
imp 1586 73
ind 38
= 17 1
subst 1283 454 1 460 215
= 1 711
refl 456
law 1592
subst 1591 456 5 715 1593
subst 1589 456 1 1590 1594
intro 1595
mp 1587 1588 1596
s 25
= 1598 9
inj 25 8
law 1600
= 811 1
+ 81 6
= 1603 1
subst 1604 1299 9 1384 215
= 1 1603
addS 17 1
law 1607
refl 1581
law 1609
subst 1606 1581 1598 1608 1610
subst 1602 1581 9 1605 1611
mp 1599 1601 1612
mp 36 215 1613
intro 1614
intro 1615
gen 1616
mp 1585 1597 1617
gen 1618
gen 1619
mp 41 1580 1620
intro 1621
+ 81 18
= 1623 1
+ 259 5
= 1625 1
+ 1090 1
+ 17 81
+ 1628 1
+ 17 82
= 1629 1630
spec 933 17 934
spec 1631 1 1632
= 1625 13
spec 412 5 413
refl 19
law 1636
subst 1634 18 1090 1635 1637
subst 1626 1627 31 1633 1638
= 1 1625
+ 259 1
+ 81 25
= 1641 1642
= 888 1115
all 1644
spec 23 17 215
spec 1645 5 1646
spec 1643 1 1647
subst 1640 19 20 1648 1637
subst 1624 19 31 1639 1649
gen 1650
gen 1651
gen 1652
mp 35 1622 1653
intro 1654
+ 17 13
+ 104 17
= 1 1657
spec 1645 1 1646
spec 932 5 1659
refl 26
law 1661
subst 1658 26 1656 1660 1662
= 1623 82
refl 20
law 1665
subst 1664 8 13 1150 1666
subst 1624 1656 26 1663 1667
subst 1626 20 26 1668 1648
gen 1669
gen 1670
gen 1671
mp 30 1655 1672
intro 1673
+ 18 307
+ 17 1299
= 1675 1676
imp 21 1677
all 1678
+ 8 0
+ 5 454
= 1680 1681
ind 21
+ 18 0
= 1684 1
= 18 25
= 1 456
refl 454
law 1688
subst 1687 454 1 460 1689
refl 8
law 1691
subst 1686 1 454 1690 1692
add0 8
law 1694
subst 1685 8 1681 1693 1695
mp 1682 1683 1696
+ 259 6
= 1698 1
s 19
s 1625
= 1701 1
s 20
s 1623
= 1704 1
+ 17 9
+ 81 1341
= 1707 82
= 1 1337
refl 1299
law 1710
subst 1709 1299 9 1384 1711
refl 1706
law 1713
subst 1708 9 1299 1712 1714
= 1 1707
addS 17 8
law 1717
subst 1716 1706 1703 1718 1714
subst 1705 1706 1676 1715 1719
= 1701 307
refl 1700
law 1722
subst 1721 19 20 215 1723
subst 1702 1703 1676 1720 1724
addS 18 1
law 1726
subst 1699 1700 1676 1725 1727
intro 1728
gen 1729
mp 1679 1697 1730
gen 1731
gen 1732
mp 24 1674 1733
intro 1734
+ 307 5
= 1299 1736
imp 14 1737
all 1738
= 454 2
ind 14
+ 0 5
= 1 1742
refl 2
law 1744
subst 1743 2 1 1543 1745
subst 1281 1 2 1746 460
mp 1740 1741 1747
= 1337 1
= 1341 1
s 13
+ 6 17
= 1 1752
spec 11 1 215
spec 10 5 1754
refl 1736
law 1756
subst 1753 1736 1751 1755 1757
= 1341 307
refl 9
law 1760
subst 1759 8 13 215 1761
subst 1750 1751 1736 1758 1762
subst 1749 9 1736 1763 1384
intro 1764
gen 1765
mp 1739 1748 1766
gen 1767
mp 16 1735 1768
intro 1769
+ 6 307
s 1299
= 1771 1772
imp 10 1773
all 1774
+ 307 0
= 1776 455
ind 10
+ 6 0
= 1779 1
= 6 307
refl 307
law 1782
subst 1781 1 454 1690 1783
add0 307
law 1785
subst 1780 307 455 1784 1786
mp 1777 1778 1787
+ 219 6
= 1789 1
s 7
+ 219 5
s 1792
= 1793 1
s 9
s 1341
= 1796 307
refl 1795
law 1798
subst 1797 9 1299 1712 1799
= 1793 307
refl 1791
law 1802
subst 1801 7 9 215 1803
subst 1794 1795 1772 1800 1804
addS 6 1
law 1806
subst 1790 1791 1772 1805 1807
intro 1808
gen 1809
mp 1775 1788 1810
gen 1811
mp 12 1770 1812
intro 1813
+ 0 307
= 1815 307
imp 3 1816
all 1817
+ 0 0
= 1819 0
ind 3
add0 0
law 1822
mp 1820 1821 1823
+ 0 6
= 1825 1
s 2
s 1742
= 1828 307
refl 1827
law 1830
subst 1829 2 1 215 1831
addS 0 1
law 1833
subst 1826 1827 307 1832 1834
intro 1835
gen 1836
mp 1818 1824 1837
mp 4 1814 1838"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((Nat.succ n2) = (n0 + n1)) → (((((n1 = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n3) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n0 + n4) = (n1 * n3)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((Nat.succ n2) = (n0 + n1)) → ((((n1 = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n3) + n4) = n2))))) → (∃ n4 : Nat, ((n0 + n4) = (n1 * n3)))))))))) :=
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
