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
  peanis_table% "v n3
v n1
+ 0 1
s 2
v n0
+ 3 4
v n2
+ 6 1
= 5 7
bot
imp 8 9
all 10
imp 11 9
s 0
+ 13 4
= 14 6
imp 15 9
all 16
imp 17 9
imp 12 18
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
* 45 1
= 49 1
all 50
* 6 1
* 5 1
+ 53 1
= 52 54
all 55
all 56
* 1 5
= 53 58
all 59
all 60
* 17 8
* 17 5
* 17 1
+ 63 64
= 62 65
all 66
all 67
all 68
* 18 1
+ 64 53
= 70 71
all 72
all 73
all 74
* 63 1
* 17 53
= 76 77
all 78
all 79
all 80
= 5 1
= 25 5
bot
imp 83 84
all 85
imp 86 84
imp 82 87
all 88
all 89
v n3
+ 91 1
= 92 17
imp 93 84
all 94
imp 95 84
= 92 5
imp 97 84
all 98
imp 99 84
imp 87 100
imp 96 101
all 102
all 103
all 104
+ 91 5
+ 106 1
= 107 18
imp 108 84
all 109
imp 110 84
imp 111 96
all 112
all 113
all 114
s 91
+ 116 5
+ 117 1
= 118 18
imp 119 84
all 120
imp 121 84
v n4
s 123
+ 124 5
+ 125 1
= 126 106
imp 127 84
all 128
imp 129 84
+ 124 1
= 131 91
imp 132 84
all 133
imp 134 84
imp 130 135
v n5
s 137
+ 138 5
+ 139 1
= 140 18
imp 141 84
all 142
imp 143 84
+ 138 1
= 145 17
imp 146 84
all 147
imp 148 84
imp 144 149
all 150
s 17
hyp
spec 114 152 153
spec 151 5 154
spec 136 1 155
s 106
+ 157 1
= 158 18
imp 159 84
all 160
imp 161 84
= 118 157
imp 163 84
all 164
imp 165 84
+ 124 17
+ 167 1
+ 123 17
s 169
= 168 170
imp 171 84
all 172
imp 173 84
+ 170 1
= 175 5
imp 176 84
all 177
imp 178 84
= 168 5
imp 180 84
all 181
imp 182 84
imp 179 183
imp 174 184
+ 138 91
+ 186 1
= 187 17
imp 188 84
all 189
imp 190 84
= 187 5
imp 192 84
all 193
imp 194 84
imp 87 195
imp 191 196
all 197
s 25
+ 152 1
spec 104 200 153
spec 198 199 201
spec 185 8 202
= 200 199
= 117 1
imp 205 183
spec 89 200 153
spec 206 199 207
+ 116 1
s 92
= 209 210
spec 11 17 153
spec 211 1 212
mp 204 208 213
mp 166 203 214
mp 162 215 153
mp 122 156 216
intro 217
gen 218
gen 219
gen 220
intro 221
+ 123 1
= 223 91
imp 224 84
all 225
imp 226 84
spec 225 1 153
+ 92 5
= 229 18
+ 123 5
+ 231 1
= 232 92
= 231 91
imp 233 234
+ 137 17
+ 236 1
= 237 8
= 236 5
imp 238 239
all 240
spec 40 92 153
spec 241 17 242
spec 235 5 243
+ 231 17
= 245 1
+ 5 91
+ 1 247
+ 169 5
= 1 249
= 249 1
+ 247 1
+ 17 123
+ 253 5
= 254 1
+ 1 91
+ 5 256
+ 91 8
+ 5 92
= 258 259
all 260
spec 34 5 153
spec 261 1 262
spec 32 91 263
+ 17 231
= 265 25
+ 1 123
= 223 267
spec 15 91 153
spec 268 1 269
refl 259
law 271
subst 266 92 256 270 272
+ 253 1
+ 17 223
= 274 275
= 107 258
all 277
spec 23 5 153
spec 278 91 279
spec 276 1 280
subst 255 259 257 273 281
subst 255 257 248 264 282
= 249 13
spec 268 5 269
refl 107
law 286
subst 284 106 247 285 287
subst 251 252 248 283 288
subst 250 107 248 289 287
+ 256 5
+ 5 123
+ 292 17
= 293 1
+ 1 106
+ 5 169
= 296 8
refl 295
law 298
subst 297 106 247 285 299
+ 292 1
+ 5 223
= 301 302
spec 23 1 153
spec 22 91 304
spec 303 5 305
subst 294 295 248 300 306
+ 1 17
= 245 308
refl 229
law 310
subst 309 92 256 270 311
subst 246 291 248 307 312
subst 246 248 107 290 313
subst 246 107 18 153 314
mp 230 244 315
mp 93 228 316
intro 317
mp 227 153 318
intro 319
gen 320
mp 110 153 321
intro 322
dne 323
intro 324
gen 325
gen 326
gen 327
mp 115 222 328
intro 329
= 223 17
imp 331 84
all 332
imp 333 84
+ 137 1
= 335 91
imp 336 84
all 337
imp 338 84
+ 123 8
= 340 17
spec 337 8 153
+ 137 18
= 343 1
= 1 91
= 1 231
refl 92
law 347
subst 346 92 17 153 348
refl 17
law 350
subst 345 17 92 349 351
= 343 13
= 1 123
= 1 236
refl 231
law 356
subst 355 231 91 153 357
refl 91
law 359
subst 354 91 231 358 360
+ 1 292
+ 236 5
= 1 363
= 363 1
+ 17 137
+ 366 5
= 367 1
+ 5 267
spec 32 123 263
+ 137 5
+ 17 371
= 372 25
+ 1 137
= 335 374
spec 15 123 153
spec 375 1 376
refl 302
law 378
subst 373 223 267 377 379
+ 366 1
+ 17 335
= 381 382
spec 278 123 279
spec 383 1 384
subst 368 302 369 380 385
subst 368 369 362 370 386
= 363 13
spec 375 5 376
refl 232
law 390
subst 388 231 292 389 391
subst 365 301 362 387 392
subst 364 232 362 393 391
+ 123 13
+ 5 17
+ 137 396
= 397 1
+ 1 231
+ 5 236
= 400 8
refl 399
law 402
subst 401 231 292 389 403
+ 137 8
+ 5 335
= 405 406
v n6
+ 408 8
+ 408 1
+ 5 410
= 409 411
all 412
spec 34 123 153
spec 413 1 414
spec 407 5 415
subst 398 399 362 404 416
= 343 335
= 25 308
spec 15 5 153
spec 419 1 420
refl 340
law 422
subst 418 8 13 421 423
subst 344 395 362 417 424
subst 344 362 232 394 425
subst 353 231 91 361 426
subst 344 92 17 352 427
mp 341 342 428
intro 429
mp 339 153 430
intro 431
gen 432
mp 95 153 433
intro 434
dne 435
mp 334 153 436
intro 437
gen 438
mp 95 153 439
intro 440
dne 441
intro 442
intro 443
gen 444
gen 445
gen 446
mp 105 330 447
intro 448
+ 5 0
= 450 1
spec 85 0 153
+ 17 0
= 453 1
add0 5
law 455
subst 454 5 1 153 456
mp 451 452 457
intro 458
intro 459
gen 460
gen 461
mp 90 449 462
intro 463
s 1
* 63 465
* 5 465
* 17 467
= 466 468
imp 78 469
all 470
* 53 0
* 1 0
* 5 473
= 472 474
ind 78
* 63 0
= 477 1
= 0 1
* 5 0
* 17 0
= 481 64
= 1 480
mul0 1
law 484
refl 473
law 486
subst 483 473 0 485 487
refl 480
law 489
subst 482 0 473 488 490
= 1 481
mul0 5
law 493
subst 492 480 0 494 490
subst 479 480 474 491 495
mul0 53
law 497
subst 478 0 474 496 498
mp 475 476 499
* 91 17
* 501 6
= 502 1
+ 76 63
* 501 5
+ 505 501
= 506 1
+ 77 63
* 91 63
+ 509 501
= 510 1
+ 53 5
* 17 512
+ 63 17
* 91 514
* 91 1
= 515 516
* 17 6
= 1 518
mulS 5 1
law 520
refl 467
law 522
subst 519 467 512 521 523
refl 513
law 525
subst 517 512 467 524 526
= 1 515
+ 63 1
* 91 529
+ 509 516
= 530 531
* 123 8
* 123 5
* 123 1
+ 534 535
= 533 536
all 537
spec 68 17 153
spec 538 53 539
spec 532 5 540
subst 528 513 508 541 526
subst 511 513 468 527 542
+ 1 501
= 506 544
refl 504
law 546
subst 545 76 77 153 547
subst 507 508 468 543 548
mulS 63 1
law 550
subst 503 504 468 549 551
intro 552
gen 553
mp 471 500 554
gen 555
gen 556
mp 81 464 557
intro 558
+ 91 17
* 560 5
= 561 1
* 1 18
* 5 560
= 564 1
* 1 17
+ 566 58
* 5 91
* 5 17
+ 568 569
= 570 1
+ 64 58
* 91 5
+ 573 569
+ 573 1
= 574 575
spec 60 1 153
spec 59 5 577
refl 572
law 579
subst 576 58 53 578 580
+ 1 569
= 570 582
spec 59 17 577
refl 567
law 585
subst 583 566 64 584 586
subst 571 572 71 581 587
* 5 92
+ 568 53
= 589 590
spec 68 1 153
spec 67 17 592
spec 591 5 593
subst 565 567 71 588 594
* 560 1
* 1 560
= 596 597
spec 60 18 153
spec 598 1 599
subst 562 563 71 595 600
gen 601
gen 602
gen 603
mp 75 559 604
intro 605
+ 5 465
* 17 607
* 17 465
+ 63 609
= 608 610
imp 66 611
all 612
+ 1 0
* 5 614
+ 53 480
= 615 616
ind 66
* 17 450
= 619 1
= 63 1
+ 53 0
+ 63 0
= 623 529
refl 622
law 625
subst 624 0 480 495 626
= 1 623
add0 53
law 629
subst 628 622 53 630 626
subst 621 622 616 627 631
= 619 64
add0 1
law 634
refl 615
law 636
subst 633 614 1 635 637
subst 620 53 616 632 638
mp 617 618 639
+ 17 6
* 91 641
= 642 1
* 17 9
s 18
* 91 645
= 646 1
+ 62 17
* 91 18
+ 649 91
= 650 1
+ 65 17
+ 501 573
+ 653 91
= 654 1
+ 64 17
+ 63 656
+ 573 91
+ 501 658
+ 501 1
= 659 660
* 91 6
= 1 662
mulS 17 1
law 664
refl 609
law 666
subst 663 609 656 665 667
refl 657
law 669
subst 661 656 609 668 670
+ 653 1
+ 501 575
= 672 673
* 123 91
+ 675 5
+ 676 1
+ 675 8
= 677 678
all 679
spec 23 63 153
spec 680 64 681
spec 674 17 682
subst 655 657 610 671 683
= 650 256
refl 648
law 686
subst 685 62 65 153 687
subst 651 652 610 684 688
mulS 17 8
law 690
subst 647 648 610 689 691
= 642 516
addS 5 1
law 694
refl 608
law 696
subst 693 607 9 695 697
subst 643 644 610 692 698
intro 699
gen 700
mp 613 640 701
gen 702
gen 703
mp 69 606 704
intro 705
* 465 5
= 467 707
imp 59 708
all 709
= 473 42
ind 59
= 480 1
* 0 5
= 1 714
spec 43 1 153
refl 42
law 717
subst 715 42 0 716 718
subst 713 0 42 719 485
mp 711 712 720
= 518 1
= 514 1
+ 58 5
* 6 17
= 1 725
spec 56 1 153
spec 55 5 727
refl 707
law 729
subst 726 707 724 728 730
= 514 308
refl 512
law 733
subst 732 53 58 153 734
subst 723 724 707 731 735
subst 722 512 707 736 521
intro 737
gen 738
mp 710 721 739
gen 740
mp 61 706 741
intro 742
* 6 465
+ 467 465
= 744 745
imp 55 746
all 747
* 465 0
+ 473 0
= 749 750
ind 55
* 6 0
= 753 1
+ 480 0
= 1 755
add0 473
law 757
refl 750
law 759
subst 756 750 473 758 760
subst 479 473 750 761 488
mul0 465
law 763
subst 754 0 750 762 764
mp 751 752 765
* 152 6
= 767 1
+ 52 6
* 152 5
+ 770 152
= 771 1
+ 54 6
+ 63 5
+ 774 152
= 775 1
+ 54 5
s 777
+ 774 17
s 779
= 780 1
+ 512 1
s 782
+ 514 5
s 784
= 785 1
+ 512 465
+ 514 6
+ 1 6
= 788 789
refl 787
law 791
subst 790 512 467 524 792
= 1 788
addS 512 1
law 795
subst 794 787 783 796 792
subst 786 787 745 793 797
= 780 465
+ 774 1
+ 529 5
= 800 801
+ 501 5
+ 803 1
+ 660 5
= 804 805
all 806
spec 29 53 153
spec 807 1 808
spec 802 5 809
refl 778
law 811
subst 799 777 782 810 812
subst 781 783 745 798 813
addS 54 5
law 815
subst 776 778 745 814 816
+ 1 152
= 771 818
refl 769
law 820
subst 819 52 54 153 821
subst 772 773 745 817 822
mulS 6 1
law 824
subst 768 769 745 823 825
intro 826
gen 827
mp 748 766 828
gen 829
mp 57 743 830
intro 831
* 45 465
= 833 465
imp 50 834
all 835
* 45 0
= 837 0
ind 50
mul0 45
law 840
mp 838 839 841
* 45 6
= 843 1
+ 49 45
* 45 5
+ 846 45
= 847 1
+ 49 0
s 849
+ 846 0
s 851
= 852 1
s 49
s 846
= 855 465
refl 854
law 857
subst 856 49 1 153 858
= 852 465
add0 49
law 861
refl 850
law 863
subst 860 849 49 862 864
subst 853 854 465 859 865
addS 49 0
law 867
subst 848 850 465 866 868
mulS 45 1
law 870
subst 844 845 465 869 871
intro 872
gen 873
mp 836 842 874
mp 51 832 875
intro 876
* 5 45
= 878 1
+ 473 1
+ 480 5
= 881 1
spec 3 1 153
= 881 13
refl 880
law 885
subst 884 473 0 485 886
subst 882 2 1 883 887
mulS 1 0
law 889
subst 879 880 1 888 890
gen 891
mp 48 877 892
intro 893
* 0 465
= 895 0
imp 43 896
all 897
* 0 0
= 899 0
ind 43
mul0 0
law 902
mp 900 901 903
* 0 6
= 905 1
+ 42 0
+ 714 0
= 908 1
add0 42
law 910
subst 909 42 0 153 911
mulS 0 1
law 913
subst 906 907 0 912 914
intro 915
gen 916
mp 898 904 917
mp 44 894 918
intro 919
+ 17 465
= 921 607
imp 922 37
imp 38 923
all 924
= 450 614
imp 926 82
ind 38
= 17 1
subst 454 614 1 635 153
= 1 453
refl 450
law 932
subst 931 450 5 456 933
subst 929 450 1 930 934
intro 935
mp 927 928 936
= 199 9
inj 25 8
law 939
= 157 1
+ 91 6
= 942 1
subst 943 607 9 695 153
= 1 942
addS 17 1
law 946
refl 921
law 948
subst 945 921 199 947 949
subst 941 921 9 944 950
mp 938 940 951
mp 36 153 952
intro 953
intro 954
gen 955
mp 925 937 956
gen 957
gen 958
mp 41 920 959
intro 960
+ 91 18
= 962 1
+ 560 5
= 964 1
+ 396 1
+ 17 91
+ 967 1
+ 17 92
= 968 969
spec 278 17 279
spec 970 1 971
= 964 13
= 92 256
spec 15 17 153
spec 974 5 975
refl 19
law 977
subst 973 18 396 976 978
subst 965 966 31 972 979
= 1 964
+ 560 1
+ 91 25
= 982 983
= 232 340
all 985
spec 23 17 153
spec 986 5 987
spec 984 1 988
subst 981 19 20 989 978
subst 963 19 31 980 990
gen 991
gen 992
gen 993
mp 35 961 994
intro 995
+ 17 13
+ 106 17
= 1 998
spec 986 1 987
spec 277 5 1000
refl 26
law 1002
subst 999 26 997 1001 1003
= 962 92
refl 20
law 1006
subst 1005 8 13 421 1007
subst 963 997 26 1004 1008
subst 965 20 26 1009 989
gen 1010
gen 1011
gen 1012
mp 30 996 1013
intro 1014
+ 18 465
+ 17 607
= 1016 1017
imp 21 1018
all 1019
+ 8 0
+ 5 614
= 1021 1022
ind 21
+ 18 0
= 1025 1
= 18 25
= 1 450
refl 614
law 1029
subst 1028 614 1 635 1030
refl 8
law 1032
subst 1027 1 614 1031 1033
add0 8
law 1035
subst 1026 8 1022 1034 1036
mp 1023 1024 1037
+ 560 6
= 1039 1
s 19
s 964
= 1042 1
s 20
s 962
= 1045 1
+ 17 9
+ 91 645
= 1048 92
= 1 641
refl 607
law 1051
subst 1050 607 9 695 1052
refl 1047
law 1054
subst 1049 9 607 1053 1055
= 1 1048
addS 17 8
law 1058
subst 1057 1047 1044 1059 1055
subst 1046 1047 1017 1056 1060
= 1042 465
refl 1041
law 1063
subst 1062 19 20 153 1064
subst 1043 1044 1017 1061 1065
addS 18 1
law 1067
subst 1040 1041 1017 1066 1068
intro 1069
gen 1070
mp 1020 1038 1071
gen 1072
gen 1073
mp 24 1015 1074
intro 1075
+ 465 5
= 607 1077
imp 14 1078
all 1079
= 614 2
ind 14
+ 0 5
= 1 1083
refl 2
law 1085
subst 1084 2 1 883 1086
subst 451 1 2 1087 635
mp 1081 1082 1088
= 641 1
= 645 1
s 13
+ 6 17
= 1 1093
spec 11 1 153
spec 10 5 1095
refl 1077
law 1097
subst 1094 1077 1092 1096 1098
= 645 465
refl 9
law 1101
subst 1100 8 13 153 1102
subst 1091 1092 1077 1099 1103
subst 1090 9 1077 1104 695
intro 1105
gen 1106
mp 1080 1089 1107
gen 1108
mp 16 1076 1109
intro 1110
+ 6 465
s 607
= 1112 1113
imp 10 1114
all 1115
+ 465 0
s 614
= 1117 1118
ind 10
+ 6 0
= 1121 1
= 6 465
refl 465
law 1124
subst 1123 1 614 1031 1125
add0 465
law 1127
subst 1122 465 1118 1126 1128
mp 1119 1120 1129
+ 152 6
= 1131 1
s 7
+ 152 5
s 1134
= 1135 1
s 9
s 645
= 1138 465
refl 1137
law 1140
subst 1139 9 607 1053 1141
= 1135 465
refl 1133
law 1144
subst 1143 7 9 153 1145
subst 1136 1137 1113 1142 1146
addS 6 1
law 1148
subst 1132 1133 1113 1147 1149
intro 1150
gen 1151
mp 1116 1130 1152
gen 1153
mp 12 1111 1154
intro 1155
+ 0 465
= 1157 465
imp 3 1158
all 1159
+ 0 0
= 1161 0
ind 3
add0 0
law 1164
mp 1162 1163 1165
+ 0 6
= 1167 1
s 2
s 1083
= 1170 465
refl 1169
law 1172
subst 1171 2 1 153 1173
addS 0 1
law 1175
subst 1168 1169 465 1174 1176
intro 1177
gen 1178
mp 1160 1166 1179
mp 4 1156 1180"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (n0 + n2)) + n3) = (n1 + n2)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (n0 + n2)) + n3) = (n1 + n2))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)))))) :=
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
