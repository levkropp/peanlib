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
v n3
s 1
v n0
* 2 3
s 4
* 1 0
v n1
+ 6 7
* 5 8
+ 0 9
* 3 8
+ 11 0
* 12 2
+ 13 7
= 10 14
all 15
all 16
all 17
all 18"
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
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n3
v n4
s 77
* 78 5
s 79
* 77 76
+ 81 17
* 80 82
+ 76 83
= 84 1
* 5 76
* 1 86
* 17 76
* 1 88
* 76 76
* 17 90
* 1 91
+ 17 88
+ 5 93
+ 92 94
+ 89 95
+ 87 96
+ 52 97
* 76 17
+ 99 5
* 1 100
+ 101 17
s 76
* 102 103
+ 104 5
* 5 82
+ 106 76
* 107 78
+ 108 17
= 1 109
= 109 1
+ 92 93
+ 89 112
+ 87 113
+ 52 114
+ 115 5
* 5 17
* 17 77
* 5 118
* 76 77
* 5 120
* 77 77
* 76 122
* 5 123
+ 76 120
+ 124 125
+ 121 126
+ 119 127
+ 117 128
+ 129 17
= 130 1
+ 114 5
+ 52 132
+ 128 17
+ 117 134
+ 117 1
= 135 136
= 134 1
+ 113 5
+ 87 139
+ 127 17
+ 119 141
+ 119 1
= 142 143
= 141 1
+ 112 5
+ 89 146
+ 126 17
+ 121 148
+ 121 1
= 149 150
= 148 1
+ 93 5
+ 92 153
+ 125 17
+ 124 155
+ 124 1
= 156 157
= 155 1
+ 5 88
+ 17 160
+ 76 25
+ 76 1
+ 17 163
= 162 164
+ 77 8
+ 77 1
+ 5 167
= 166 168
all 169
hyp
spec 34 17 171
spec 170 5 172
spec 165 88 173
+ 88 5
+ 17 175
+ 120 17
+ 76 177
= 178 163
+ 120 1
+ 1 120
= 180 181
spec 15 88 171
spec 182 5 183
refl 176
law 185
subst 179 175 160 184 186
+ 125 1
+ 76 180
= 188 189
+ 77 5
+ 191 1
= 192 166
all 193
spec 23 17 171
spec 194 88 195
spec 190 5 196
subst 159 176 161 187 197
subst 159 161 94 174 198
refl 154
law 200
subst 158 153 94 199 201
+ 126 1
+ 124 188
= 203 204
v n5
* 206 206
* 77 207
* 17 208
+ 209 5
+ 210 1
+ 209 8
= 211 212
all 213
spec 23 92 171
spec 214 93 215
spec 205 5 216
subst 152 154 95 202 217
refl 147
law 219
subst 151 146 95 218 220
+ 127 1
+ 121 203
= 222 223
* 77 206
* 17 225
+ 226 5
+ 227 1
+ 226 8
= 228 229
all 230
spec 23 89 171
spec 231 112 232
spec 224 5 233
subst 145 147 96 221 234
refl 140
law 236
subst 144 139 96 235 237
+ 128 1
+ 119 222
= 239 240
* 76 206
* 17 242
+ 243 5
+ 244 1
+ 243 8
= 245 246
all 247
spec 23 87 171
spec 248 113 249
spec 241 5 250
subst 138 140 97 238 251
refl 133
law 253
subst 137 132 97 252 254
+ 129 1
+ 117 239
= 256 257
+ 175 1
+ 88 8
= 259 260
all 261
spec 23 52 171
spec 262 114 263
spec 258 5 264
subst 131 133 98 255 265
+ 1 17
= 109 267
= 108 1
+ 89 17
+ 52 270
+ 39 76
* 271 272
+ 121 76
+ 117 274
+ 39 77
* 275 276
= 277 1
+ 52 87
+ 279 113
+ 117 119
+ 281 1
+ 117 143
= 282 283
spec 262 87 263
spec 284 113 285
* 52 272
* 270 272
+ 287 288
* 117 276
* 274 276
+ 290 291
= 292 1
+ 279 288
+ 281 291
= 295 282
= 291 1
+ 89 92
+ 298 93
+ 121 124
+ 300 1
+ 121 157
= 301 302
spec 231 92 232
spec 303 93 304
* 89 272
* 17 272
+ 306 307
* 121 276
* 76 276
+ 309 310
= 311 1
+ 298 307
+ 300 310
= 314 301
= 310 1
* 17 39
+ 317 88
* 76 39
+ 319 120
= 320 181
spec 41 17 171
refl 318
law 323
subst 321 317 17 322 324
+ 39 1
* 76 326
* 76 1
+ 319 328
= 327 329
* 77 8
* 77 5
* 77 1
+ 332 333
= 331 334
all 335
spec 62 17 171
spec 336 39 337
spec 330 76 338
subst 316 318 93 325 339
refl 313
law 341
subst 315 307 93 340 342
+ 1 310
= 311 344
= 309 1
* 89 39
* 89 76
+ 347 348
* 121 39
* 121 77
+ 350 351
= 352 1
+ 89 348
+ 121 351
= 355 150
= 351 1
* 88 76
* 1 358
* 120 77
* 5 360
= 361 47
* 120 1
* 76 333
= 363 364
* 332 1
* 77 47
= 366 367
all 368
spec 74 17 171
spec 369 76 370
spec 365 76 371
refl 359
law 373
subst 362 358 91 372 374
* 121 1
* 5 363
= 376 377
spec 74 1 171
spec 73 88 379
spec 378 76 380
subst 357 359 92 375 381
refl 354
law 383
subst 356 348 92 382 384
+ 1 351
= 352 386
spec 41 89 171
refl 349
law 389
subst 387 347 89 388 390
subst 353 354 298 385 391
* 121 326
+ 350 376
= 393 394
* 226 8
* 226 5
* 226 1
+ 397 398
= 396 399
all 400
spec 62 89 171
spec 401 39 402
spec 395 76 403
subst 346 349 298 392 404
refl 308
law 406
subst 345 306 298 405 407
subst 312 313 299 343 408
* 274 1
+ 376 328
= 410 411
* 227 1
+ 398 47
= 413 414
all 415
spec 68 89 171
spec 416 17 417
spec 412 272 418
subst 297 308 299 409 419
subst 297 299 113 305 420
refl 294
law 422
subst 296 288 113 421 423
+ 1 291
= 292 425
= 290 1
* 52 39
* 52 76
+ 428 429
* 117 39
* 117 77
+ 431 432
= 433 1
+ 52 429
+ 117 432
= 436 136
* 117 1
* 5 58
= 438 439
spec 73 5 379
spec 440 76 441
refl 435
law 443
subst 437 429 87 442 444
+ 1 432
= 433 446
spec 41 52 171
refl 430
law 449
subst 447 428 52 448 450
subst 434 435 279 445 451
* 117 326
+ 431 438
= 453 454
* 88 8
* 88 5
* 88 1
+ 457 458
= 456 459
all 460
spec 62 52 171
spec 461 39 462
spec 455 76 463
subst 427 430 279 452 464
refl 289
law 466
subst 426 287 279 465 467
subst 293 294 280 424 468
* 275 1
+ 438 410
= 470 471
* 175 1
+ 458 47
= 473 474
all 475
spec 68 52 171
spec 476 270 477
spec 472 272 478
subst 278 289 280 469 479
subst 278 280 115 286 480
* 271 103
* 275 78
= 483 470
= 78 1
+ 76 39
+ 1 77
= 167 487
spec 15 76 171
spec 488 39 489
+ 77 39
= 1 491
= 491 1
+ 76 0
s 494
+ 77 0
s 496
s 1
= 497 498
add0 76
law 500
refl 495
law 502
subst 499 494 76 501 503
addS 76 0
law 505
subst 493 495 103 504 506
refl 486
law 508
subst 492 486 103 507 509
subst 485 486 272 490 510
refl 482
law 512
subst 484 103 272 511 513
* 1 78
= 108 515
= 107 1
+ 52 89
+ 518 17
+ 117 121
+ 520 1
+ 117 150
= 521 522
spec 262 89 263
spec 523 17 524
+ 1 76
= 107 526
= 106 1
* 1 160
* 5 25
+ 117 47
= 530 531
spec 62 1 171
spec 61 5 533
spec 532 88 534
= 106 47
= 82 1
= 82 267
* 1 77
= 333 539
spec 54 76 171
spec 540 17 541
refl 100
law 543
subst 538 99 88 542 544
subst 537 175 160 184 545
refl 101
law 547
subst 536 100 160 546 548
subst 528 529 518 535 549
refl 102
law 551
subst 527 101 518 550 552
subst 517 519 271 525 553
refl 104
law 555
subst 516 102 271 554 556
subst 269 482 273 514 557
subst 269 273 115 481 558
refl 105
law 560
subst 268 104 115 559 561
subst 111 116 98 266 562
subst 110 105 98 563 561
+ 92 160
+ 89 565
+ 87 566
+ 52 567
+ 17 568
+ 17 120
+ 124 570
+ 121 571
+ 119 572
+ 117 573
+ 76 574
= 575 1
+ 17 567
+ 52 577
+ 76 573
+ 117 579
= 580 136
= 579 1
+ 17 566
+ 87 583
+ 76 572
+ 119 585
= 586 143
= 585 1
+ 17 565
+ 89 589
+ 76 571
+ 121 591
= 592 150
= 591 1
+ 92 161
+ 76 570
+ 124 596
= 597 157
refl 595
law 599
subst 598 161 94 174 600
+ 76 157
+ 124 163
= 602 603
spec 170 92 172
spec 604 160 605
subst 594 595 95 601 606
refl 590
law 608
subst 593 589 95 607 609
+ 76 150
+ 121 163
= 611 612
spec 170 89 172
spec 613 565 614
subst 588 590 96 610 615
refl 584
law 617
subst 587 583 96 616 618
+ 76 143
+ 119 163
= 620 621
spec 170 87 172
spec 622 566 623
subst 582 584 97 619 624
refl 578
law 626
subst 581 577 97 625 627
+ 76 136
+ 117 163
= 629 630
spec 170 52 172
spec 631 567 632
subst 576 578 98 628 633
= 84 163
* 103 1
s 636
* 637 100
= 83 1
* 1 76
+ 1 640
+ 39 641
* 642 160
* 5 77
+ 5 644
+ 39 645
* 646 570
= 647 1
+ 87 298
+ 52 649
+ 160 650
+ 119 300
+ 117 652
+ 570 653
= 654 1
+ 92 88
+ 89 656
+ 87 657
+ 52 658
+ 5 659
+ 124 120
+ 121 661
+ 119 662
+ 117 663
+ 17 664
= 665 1
+ 5 658
+ 52 667
+ 17 663
+ 117 669
= 670 136
= 669 1
+ 5 657
+ 87 673
+ 17 662
+ 119 675
= 676 143
= 675 1
+ 5 656
+ 89 679
+ 17 661
+ 121 681
= 682 150
+ 17 157
+ 124 25
= 684 685
+ 76 8
+ 5 163
= 687 688
all 689
spec 34 5 171
spec 690 92 691
spec 686 88 692
refl 680
law 694
subst 683 679 565 693 695
+ 17 150
+ 121 25
= 697 698
spec 690 89 691
spec 699 656 700
subst 678 680 566 696 701
refl 674
law 703
subst 677 673 566 702 704
+ 17 143
+ 119 25
= 706 707
spec 690 87 691
spec 708 657 709
subst 672 674 567 705 710
refl 668
law 712
subst 671 667 567 711 713
+ 17 136
+ 117 25
= 715 716
spec 690 52 691
spec 717 658 718
subst 666 668 568 714 719
+ 88 650
+ 5 721
+ 120 653
+ 17 723
= 724 25
= 723 1
+ 88 649
+ 52 727
+ 120 652
+ 117 729
= 730 136
= 729 1
+ 88 298
+ 87 733
+ 120 300
+ 119 735
= 736 143
= 735 1
+ 88 92
+ 89 739
+ 120 124
+ 121 741
= 742 150
spec 182 92 183
refl 740
law 745
subst 743 739 656 744 746
+ 120 150
+ 121 180
= 748 749
+ 225 8
+ 225 1
+ 5 752
= 751 753
all 754
spec 34 88 171
spec 755 89 756
spec 750 92 757
subst 738 740 657 747 758
refl 734
law 760
subst 737 733 657 759 761
+ 120 143
+ 119 180
= 763 764
spec 755 87 756
spec 765 298 766
subst 732 734 658 762 767
refl 728
law 769
subst 731 727 658 768 770
+ 120 136
+ 117 180
= 772 773
spec 755 52 756
spec 774 649 775
subst 726 728 659 771 776
refl 722
law 778
subst 725 721 659 777 779
+ 570 1
+ 17 180
= 781 782
+ 76 5
+ 784 1
= 785 687
all 786
spec 23 5 171
spec 787 88 788
spec 783 650 789
subst 655 722 660 780 790
subst 655 660 568 720 791
* 39 160
* 641 160
+ 793 794
* 39 570
* 645 570
+ 796 797
= 798 1
+ 160 794
+ 570 797
= 801 781
= 797 1
+ 87 92
+ 518 804
+ 119 124
+ 520 806
= 807 1
+ 89 804
+ 52 809
+ 121 806
+ 117 811
= 812 136
+ 121 143
+ 119 150
= 814 815
+ 226 1
+ 5 817
= 229 818
all 819
spec 34 89 171
spec 820 87 821
spec 816 92 822
refl 810
law 824
subst 813 809 649 823 825
spec 523 804 524
subst 808 810 650 826 827
* 640 160
+ 529 829
* 5 570
* 644 570
+ 831 832
= 833 1
+ 518 829
+ 520 832
= 836 521
= 832 1
* 640 5
* 640 88
+ 839 840
* 644 17
* 644 120
+ 842 843
= 844 1
+ 87 840
+ 119 843
= 847 143
= 843 1
* 76 88
* 1 850
* 77 120
* 5 852
= 853 47
= 852 1
* 99 76
* 81 77
= 857 539
refl 856
law 859
subst 858 99 88 542 860
= 1 857
* 81 1
* 77 328
= 863 864
* 206 5
* 866 1
* 206 47
= 867 868
all 869
spec 74 76 171
spec 870 17 871
spec 865 76 872
subst 862 856 850 873 860
subst 855 856 358 861 874
subst 855 358 91 372 875
refl 851
law 877
subst 854 850 91 876 878
* 644 1
* 5 333
= 880 881
spec 73 76 379
spec 882 88 883
subst 849 851 92 879 884
refl 846
law 886
subst 848 840 92 885 887
+ 1 843
= 844 889
= 842 1
* 76 5
* 1 892
* 77 17
* 5 894
= 895 47
spec 540 5 541
refl 893
law 898
subst 896 892 86 897 899
spec 882 5 883
subst 891 893 87 900 901
refl 841
law 903
subst 890 839 87 902 904
subst 845 846 804 888 905
* 644 25
+ 842 880
= 907 908
* 17 206
* 910 8
* 910 5
* 910 1
+ 912 913
= 911 914
all 915
spec 62 640 171
spec 916 5 917
spec 909 88 918
subst 838 841 804 906 919
refl 835
law 921
subst 837 829 804 920 922
+ 1 832
= 833 924
refl 830
law 926
subst 925 529 518 535 927
subst 834 835 805 923 928
* 645 1
+ 47 880
= 930 931
spec 68 1 171
spec 67 640 933
spec 932 160 934
subst 803 830 805 929 935
subst 803 805 650 828 936
refl 800
law 938
subst 802 794 650 937 939
+ 1 797
= 798 941
= 796 1
* 39 5
* 39 88
+ 944 945
* 39 17
* 39 120
+ 947 948
= 949 1
+ 5 945
+ 17 948
= 952 25
spec 44 88 171
refl 951
law 955
subst 953 945 88 954 956
+ 1 948
= 949 958
spec 44 5 171
refl 946
law 961
subst 959 944 5 960 962
subst 950 951 160 957 963
* 39 25
+ 947 43
= 965 966
* 39 8
+ 944 43
= 968 969
all 970
spec 62 39 171
spec 971 5 972
spec 967 88 973
subst 943 946 160 964 974
refl 795
law 976
subst 942 793 160 975 977
subst 799 800 651 940 978
* 646 1
+ 43 930
= 980 981
+ 39 5
* 983 1
+ 43 47
= 984 985
all 986
spec 68 39 171
spec 987 641 988
spec 982 160 989
subst 648 795 651 979 990
subst 648 651 568 792 991
* 642 100
* 646 82
= 994 980
refl 993
law 996
subst 995 100 160 546 997
* 1 82
= 83 999
= 80 1
+ 641 39
+ 645 39
= 1003 1
+ 39 640
+ 1 1005
+ 5 326
+ 39 8
= 1007 1008
spec 34 1 171
spec 33 39 1010
spec 1009 640 1011
+ 640 39
+ 1 1013
+ 644 39
+ 5 1015
= 1016 8
+ 644 1
+ 1 644
= 1018 1019
spec 15 640 171
spec 1020 39 1021
refl 1014
law 1023
subst 1017 1013 1005 1022 1024
+ 645 1
+ 5 1018
= 1026 1027
spec 23 1 171
spec 22 640 1029
spec 1028 39 1030
subst 1004 1014 1006 1025 1031
subst 1004 1006 642 1012 1032
s 641
= 1 1003
+ 641 0
s 1036
+ 645 0
s 1038
= 1039 498
add0 641
law 1041
refl 1037
law 1043
subst 1040 1036 641 1042 1044
addS 641 0
law 1046
subst 1004 1037 1034 1045 1047
refl 1002
law 1049
subst 1035 1002 1034 1048 1050
= 80 498
= 79 1
* 272 1
* 276 5
= 1055 1
+ 43 328
+ 944 332
= 1058 1
+ 1 328
+ 5 332
= 1061 8
spec 540 1 541
refl 1060
law 1064
subst 1062 328 640 1063 1065
+ 1 332
= 1058 1067
spec 44 1 171
refl 1057
law 1070
subst 1068 43 1 1069 1071
subst 1059 1060 641 1066 1072
* 276 1
+ 43 333
= 1074 1075
spec 987 76 988
spec 1076 1 1077
subst 1056 1057 641 1073 1078
= 79 52
refl 636
law 1081
subst 1080 103 272 511 1082
subst 1053 1054 641 1079 1083
refl 637
law 1085
subst 1052 636 641 1084 1086
subst 1001 1034 1002 1051 1087
subst 1001 1002 642 1033 1088
refl 638
law 1090
subst 1000 637 642 1089 1091
subst 639 993 643 998 1092
subst 639 643 568 992 1093
+ 17 638
refl 1095
law 1096
subst 635 638 568 1094 1097
subst 85 569 98 634 1098
subst 85 98 105 564 1099
gen 1100
gen 1101
gen 1102
gen 1103
intro 1104
* 57 498
* 5 498
* 17 1107
= 1106 1108
imp 72 1109
all 1110
* 47 0
* 1 0
* 5 1113
= 1112 1114
ind 72
* 57 0
= 1117 1
= 0 1
* 5 0
* 17 0
= 1121 58
= 1 1120
mul0 1
law 1124
refl 1113
law 1126
subst 1123 1113 0 1125 1127
refl 1120
law 1129
subst 1122 0 1113 1128 1130
= 1 1121
mul0 5
law 1133
subst 1132 1120 0 1134 1130
subst 1119 1120 1114 1131 1135
mul0 47
law 1137
subst 1118 0 1114 1136 1138
mp 1115 1116 1139
* 99 6
= 1141 1
+ 70 57
* 99 5
+ 1144 99
= 1145 1
+ 71 57
* 76 57
+ 1148 99
= 1149 1
+ 47 5
* 17 1151
+ 57 17
* 76 1153
= 1154 328
* 17 6
= 1 1156
mulS 5 1
law 1158
refl 1107
law 1160
subst 1157 1107 1151 1159 1161
refl 1152
law 1163
subst 1155 1151 1107 1162 1164
= 1 1154
+ 57 1
* 76 1167
+ 1148 328
= 1168 1169
spec 336 47 337
spec 1170 5 1171
subst 1166 1152 1147 1172 1164
subst 1150 1152 1108 1165 1173
+ 1 99
= 1145 1175
refl 1143
law 1177
subst 1176 70 71 171 1178
subst 1146 1147 1108 1174 1179
mulS 57 1
law 1181
subst 1142 1143 1108 1180 1182
intro 1183
gen 1184
mp 1111 1140 1185
gen 1186
gen 1187
mp 75 1105 1188
intro 1189
+ 76 17
* 1191 5
= 1192 1
* 1 18
* 5 1191
= 1195 1
* 1 17
+ 1197 52
+ 86 117
= 1199 1
+ 58 52
+ 892 117
+ 892 1
= 1202 1203
spec 54 1 171
spec 53 5 1205
refl 1201
law 1207
subst 1204 52 47 1206 1208
+ 1 117
= 1199 1210
spec 53 17 1205
refl 1198
law 1213
subst 1211 1197 58 1212 1214
subst 1200 1201 65 1209 1215
* 5 163
+ 86 47
= 1217 1218
spec 61 17 533
spec 1219 5 1220
subst 1196 1198 65 1216 1221
* 1191 1
* 1 1191
= 1223 1224
spec 54 18 171
spec 1225 1 1226
subst 1193 1194 65 1222 1227
gen 1228
gen 1229
gen 1230
mp 69 1190 1231
intro 1232
+ 5 498
* 17 1234
* 17 498
+ 57 1236
= 1235 1237
imp 60 1238
all 1239
+ 1 0
* 5 1241
+ 47 1120
= 1242 1243
ind 60
+ 5 0
* 17 1246
= 1247 1
= 57 1
+ 47 0
+ 57 0
= 1251 1167
refl 1250
law 1253
subst 1252 0 1120 1135 1254
= 1 1251
add0 47
law 1257
subst 1256 1250 47 1258 1254
subst 1249 1250 1243 1255 1259
= 1247 58
add0 1
law 1262
refl 1242
law 1264
subst 1261 1241 1 1263 1265
subst 1248 47 1243 1260 1266
mp 1244 1245 1267
+ 17 6
* 76 1269
= 1270 1
* 17 9
s 18
* 76 1273
= 1274 1
+ 56 17
* 76 18
+ 1277 76
= 1278 1
+ 59 17
+ 99 892
+ 1281 76
= 1282 1
+ 58 17
+ 57 1284
+ 892 76
+ 99 1286
+ 99 1
= 1287 1288
* 76 6
= 1 1290
mulS 17 1
law 1292
refl 1236
law 1294
subst 1291 1236 1284 1293 1295
refl 1285
law 1297
subst 1289 1284 1236 1296 1298
+ 1281 1
+ 99 1203
= 1300 1301
+ 81 5
+ 1303 1
+ 81 8
= 1304 1305
all 1306
spec 23 57 171
spec 1307 58 1308
spec 1302 17 1309
subst 1283 1285 1237 1299 1310
= 1278 526
refl 1276
law 1313
subst 1312 56 59 171 1314
subst 1279 1280 1237 1311 1315
mulS 17 8
law 1317
subst 1275 1276 1237 1316 1318
= 1270 328
addS 5 1
law 1321
refl 1235
law 1323
subst 1320 1234 9 1322 1324
subst 1271 1272 1237 1319 1325
intro 1326
gen 1327
mp 1240 1268 1328
gen 1329
gen 1330
mp 63 1233 1331
intro 1332
* 498 5
= 1107 1334
imp 53 1335
all 1336
= 1113 36
ind 53
= 1120 1
* 0 5
= 1 1341
spec 37 1 171
refl 36
law 1344
subst 1342 36 0 1343 1345
subst 1340 0 36 1346 1125
mp 1338 1339 1347
= 1156 1
= 1153 1
+ 52 5
* 6 17
= 1 1352
spec 50 1 171
spec 49 5 1354
refl 1334
law 1356
subst 1353 1334 1351 1355 1357
= 1153 267
refl 1151
law 1360
subst 1359 47 52 171 1361
subst 1350 1351 1334 1358 1362
subst 1349 1151 1334 1363 1159
intro 1364
gen 1365
mp 1337 1348 1366
gen 1367
mp 55 1333 1368
intro 1369
* 6 498
+ 1107 498
= 1371 1372
imp 49 1373
all 1374
* 498 0
+ 1113 0
= 1376 1377
ind 49
* 6 0
= 1380 1
+ 1120 0
= 1 1382
add0 1113
law 1384
refl 1377
law 1386
subst 1383 1377 1113 1385 1387
subst 1119 1113 1377 1388 1128
mul0 498
law 1390
subst 1381 0 1377 1389 1391
mp 1378 1379 1392
s 17
* 1394 6
= 1395 1
+ 46 6
* 1394 5
+ 1398 1394
= 1399 1
+ 48 6
+ 57 5
+ 1402 1394
= 1403 1
+ 48 5
s 1405
+ 1402 17
s 1407
= 1408 1
+ 1151 1
s 1410
+ 1153 5
s 1412
= 1413 1
+ 1151 498
+ 1153 6
+ 1 6
= 1416 1417
refl 1415
law 1419
subst 1418 1151 1107 1162 1420
= 1 1416
addS 1151 1
law 1423
subst 1422 1415 1411 1424 1420
subst 1414 1415 1372 1421 1425
= 1408 498
+ 1402 1
+ 1167 5
= 1428 1429
+ 100 1
+ 1288 5
= 1431 1432
all 1433
spec 29 47 171
spec 1434 1 1435
spec 1430 5 1436
refl 1406
law 1438
subst 1427 1405 1410 1437 1439
subst 1409 1411 1372 1426 1440
addS 48 5
law 1442
subst 1404 1406 1372 1441 1443
+ 1 1394
= 1399 1445
refl 1397
law 1447
subst 1446 46 48 171 1448
subst 1400 1401 1372 1444 1449
mulS 6 1
law 1451
subst 1396 1397 1372 1450 1452
intro 1453
gen 1454
mp 1375 1393 1455
gen 1456
mp 51 1370 1457
intro 1458
* 39 498
= 1460 498
imp 44 1461
all 1462
* 39 0
= 1464 0
ind 44
mul0 39
law 1467
mp 1465 1466 1468
* 39 6
= 1470 1
+ 43 39
+ 944 39
= 1473 1
+ 43 0
s 1475
+ 944 0
s 1477
= 1478 1
s 43
s 944
= 1481 498
refl 1480
law 1483
subst 1482 43 1 171 1484
= 1478 498
add0 43
law 1487
refl 1476
law 1489
subst 1486 1475 43 1488 1490
subst 1479 1480 498 1485 1491
addS 43 0
law 1493
subst 1474 1476 498 1492 1494
mulS 39 1
law 1496
subst 1471 1472 498 1495 1497
intro 1498
gen 1499
mp 1463 1469 1500
mp 45 1459 1501
intro 1502
* 5 39
= 1504 1
+ 1113 1
+ 1120 5
= 1507 1
spec 3 1 171
= 1507 13
refl 1506
law 1511
subst 1510 1113 0 1125 1512
subst 1508 2 1 1509 1513
mulS 1 0
law 1515
subst 1505 1506 1 1514 1516
gen 1517
mp 42 1503 1518
intro 1519
* 0 498
= 1521 0
imp 37 1522
all 1523
* 0 0
= 1525 0
ind 37
mul0 0
law 1528
mp 1526 1527 1529
* 0 6
= 1531 1
+ 36 0
+ 1341 0
= 1534 1
add0 36
law 1536
subst 1535 36 0 171 1537
mulS 0 1
law 1539
subst 1532 1533 0 1538 1540
intro 1541
gen 1542
mp 1524 1530 1543
mp 38 1520 1544
intro 1545
+ 76 18
= 1547 1
+ 1191 5
= 1549 1
+ 5 17
+ 1551 1
+ 17 76
+ 1553 1
= 1554 164
spec 787 17 788
spec 1555 1 1556
= 1549 13
= 163 526
spec 15 17 171
spec 1559 5 1560
refl 19
law 1562
subst 1558 18 1551 1561 1563
subst 1550 1552 31 1557 1564
= 1 1549
+ 1191 1
= 1567 162
spec 194 5 195
spec 1568 1 1569
subst 1566 19 20 1570 1563
subst 1548 19 31 1565 1571
gen 1572
gen 1573
gen 1574
mp 35 1546 1575
intro 1576
+ 17 13
+ 784 17
= 1 1579
spec 194 1 195
spec 786 5 1581
refl 26
law 1583
subst 1580 26 1578 1582 1584
= 1547 163
= 25 267
spec 15 5 171
spec 1587 1 1588
refl 20
law 1590
subst 1586 8 13 1589 1591
subst 1548 1578 26 1585 1592
subst 1550 20 26 1593 1570
gen 1594
gen 1595
gen 1596
mp 30 1577 1597
intro 1598
+ 18 498
+ 17 1234
= 1600 1601
imp 21 1602
all 1603
+ 8 0
+ 5 1241
= 1605 1606
ind 21
+ 18 0
= 1609 1
= 18 25
= 1 1246
refl 1241
law 1613
subst 1612 1241 1 1263 1614
refl 8
law 1616
subst 1611 1 1241 1615 1617
add0 8
law 1619
subst 1610 8 1606 1618 1620
mp 1607 1608 1621
+ 1191 6
= 1623 1
s 19
s 1549
= 1626 1
s 20
s 1547
= 1629 1
+ 17 9
+ 76 1273
= 1632 163
= 1 1269
refl 1234
law 1635
subst 1634 1234 9 1322 1636
refl 1631
law 1638
subst 1633 9 1234 1637 1639
= 1 1632
addS 17 8
law 1642
subst 1641 1631 1628 1643 1639
subst 1630 1631 1601 1640 1644
= 1626 498
refl 1625
law 1647
subst 1646 19 20 171 1648
subst 1627 1628 1601 1645 1649
addS 18 1
law 1651
subst 1624 1625 1601 1650 1652
intro 1653
gen 1654
mp 1604 1622 1655
gen 1656
gen 1657
mp 24 1599 1658
intro 1659
+ 498 5
= 1234 1661
imp 14 1662
all 1663
= 1241 2
ind 14
= 1246 1
+ 0 5
= 1 1668
refl 2
law 1670
subst 1669 2 1 1509 1671
subst 1667 1 2 1672 1263
mp 1665 1666 1673
= 1269 1
= 1273 1
s 13
+ 6 17
= 1 1678
spec 11 1 171
spec 10 5 1680
refl 1661
law 1682
subst 1679 1661 1677 1681 1683
= 1273 498
refl 9
law 1686
subst 1685 8 13 171 1687
subst 1676 1677 1661 1684 1688
subst 1675 9 1661 1689 1322
intro 1690
gen 1691
mp 1664 1674 1692
gen 1693
mp 16 1660 1694
intro 1695
+ 6 498
s 1234
= 1697 1698
imp 10 1699
all 1700
+ 498 0
s 1241
= 1702 1703
ind 10
+ 6 0
= 1706 1
= 6 498
refl 498
law 1709
subst 1708 1 1241 1615 1710
add0 498
law 1712
subst 1707 498 1703 1711 1713
mp 1704 1705 1714
+ 1394 6
= 1716 1
s 7
+ 1394 5
s 1719
= 1720 1
s 9
s 1273
= 1723 498
refl 1722
law 1725
subst 1724 9 1234 1637 1726
= 1720 498
refl 1718
law 1729
subst 1728 7 9 171 1730
subst 1721 1722 1698 1727 1731
addS 6 1
law 1733
subst 1717 1718 1698 1732 1734
intro 1735
gen 1736
mp 1701 1715 1737
gen 1738
mp 12 1696 1739
intro 1740
+ 0 498
= 1742 498
imp 3 1743
all 1744
+ 0 0
= 1746 0
ind 3
add0 0
law 1749
mp 1747 1748 1750
+ 0 6
= 1752 1
s 2
s 1668
= 1755 498
refl 1754
law 1757
subst 1756 2 1 171 1758
addS 0 1
law 1760
subst 1753 1754 498 1759 1761
intro 1762
gen 1763
mp 1745 1751 1764
mp 4 1741 1765"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n1 + ((Nat.succ ((Nat.succ n0) * n3)) * ((n0 * n1) + n2))) = ((((n3 * ((n0 * n1) + n2)) + n1) * (Nat.succ n0)) + n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((n1 + ((Nat.succ ((Nat.succ n0) * n3)) * ((n0 * n1) + n2))) = ((((n3 * ((n0 * n1) + n2)) + n1) * (Nat.succ n0)) + n2)))))) :=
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
