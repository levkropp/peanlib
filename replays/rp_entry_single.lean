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
s 0
v n0
+ 1 2
v n3
s 4
v n4
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n5
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
v n1
s 24
+ 25 2
= 26 8
imp 27 10
all 28
imp 29 10
+ 15 24
= 14 31
imp 32 10
all 33
imp 34 10
imp 35 10
imp 30 36
imp 37 10
= 24 2
imp 38 39
imp 23 40
all 41
all 42
all 43
all 44
all 45"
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
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 7 291
imp 292 89
all 293
imp 294 89
* 291 1
+ 296 5
= 297 208
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 155 291
imp 305 89
all 306
imp 307 89
+ 296 17
= 309 208
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
+ 229 1
* 206 208
s 318
= 317 319
imp 320 89
all 321
imp 322 89
* 319 1
+ 324 107
v n6
= 325 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 323 331
imp 332 89
= 7 319
imp 334 89
all 335
imp 336 89
+ 324 5
= 338 326
imp 339 89
all 340
imp 341 89
imp 342 89
imp 337 343
imp 344 89
= 17 1
imp 345 346
imp 333 347
* 209 326
s 349
= 155 350
imp 351 89
all 352
imp 353 89
* 350 1
+ 355 17
v n7
= 356 357
imp 358 89
all 359
imp 360 89
imp 361 89
imp 354 362
imp 363 89
= 7 350
imp 365 89
all 366
imp 367 89
+ 355 5
= 369 357
imp 370 89
all 371
imp 372 89
imp 373 89
imp 368 374
imp 375 89
imp 376 99
imp 364 377
all 378
v n8
= 235 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 233 385
imp 386 89
= 247 380
imp 388 89
all 389
imp 390 89
imp 391 89
imp 246 392
imp 393 89
imp 394 99
imp 387 395
all 396
all 397
hyp
spec 259 122 399
spec 398 261 400
spec 379 5 401
spec 348 1 402
* 1 291
+ 404 17
= 208 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 308 410
imp 411 89
* 1 319
+ 413 5
= 326 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 337 419
imp 420 89
imp 421 345
* 154 326
s 423
= 7 424
imp 425 89
all 426
imp 427 89
* 1 424
+ 429 5
= 357 430
imp 431 89
all 432
imp 433 89
imp 434 89
imp 428 435
imp 436 89
* 424 1
+ 438 5
= 439 357
imp 440 89
all 441
imp 442 89
imp 443 89
imp 428 444
imp 445 89
imp 437 446
all 447
= 380 268
imp 449 89
all 450
imp 451 89
imp 452 89
imp 266 453
imp 454 89
= 277 380
imp 456 89
all 457
imp 458 89
imp 459 89
imp 266 460
imp 461 89
imp 455 462
all 463
all 464
spec 288 122 399
spec 465 107 466
spec 448 17 467
spec 422 5 468
mp 412 469 399
mp 316 403 470
+ 404 5
= 208 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 295 477
imp 478 89
spec 422 1 468
mp 479 480 399
mp 304 471 481
intro 482
intro 483
gen 484
gen 485
gen 486
gen 487
gen 488
intro 489
mp 266 399 399
intro 491
intro 492
mp 274 399 493
intro 494
dne 495
mp 266 399 496
mp 272 399 399
intro 498
intro 499
mp 274 399 500
intro 501
dne 502
spec 311 1 399
* 291 5
+ 505 17
= 506 1
= 1 208
refl 122
law 509
subst 508 122 268 399 510
= 506 42
= 296 404
spec 66 262 399
spec 513 1 514
refl 277
law 516
subst 512 276 267 515 517
subst 507 268 122 511 518
mp 278 504 519
intro 520
mp 313 399 521
intro 522
gen 523
mp 271 503 524
intro 525
dne 526
mp 281 497 527
intro 528
intro 529
gen 530
gen 531
gen 532
gen 533
mp 289 490 534
intro 535
imp 219 89
all 537
= 107 17
+ 214 17
= 215 540
+ 1 122
+ 1 107
= 542 543
= 122 107
imp 544 545
+ 1 208
= 547 13
= 208 5
imp 548 549
all 550
spec 46 107 399
spec 551 17 552
spec 546 214 553
* 209 17
+ 555 122
= 556 1
= 326 1
* 209 1
+ 559 107
+ 555 107
= 560 561
= 1 5
= 1 17
= 8 107
imp 565 89
all 566
imp 567 89
imp 568 346
imp 116 569
spec 197 5 399
spec 570 1 571
= 317 209
imp 573 89
all 574
imp 575 89
s 326
= 207 577
imp 578 89
all 579
imp 580 89
* 209 5
+ 582 107
= 583 326
+ 559 122
= 585 326
imp 586 182
imp 584 587
imp 581 588
+ 209 1
s 357
= 590 591
imp 592 89
all 593
imp 594 89
* 577 5
+ 596 122
= 597 357
* 577 1
+ 599 208
= 600 357
imp 601 182
imp 598 602
imp 595 603
all 604
+ 577 1
s 380
= 606 607
imp 608 89
all 609
imp 610 89
* 591 5
+ 612 208
= 613 380
* 591 1
+ 615 17
= 616 380
imp 617 182
imp 614 618
imp 611 619
all 620
all 621
v n9
s 623
= 207 624
imp 625 89
all 626
imp 627 89
* 607 5
+ 629 107
= 630 623
* 607 1
+ 632 17
= 633 623
imp 634 182
imp 631 635
imp 628 636
all 637
all 638
all 639
v n10
= 215 641
= 218 641
imp 643 182
imp 642 644
imp 213 645
all 646
all 647
all 648
all 649
spec 227 208 399
spec 650 122 651
spec 640 17 652
spec 622 107 653
spec 605 1 654
spec 589 5 655
mp 576 656 399
mp 219 657 399
mp 216 658 399
mp 103 572 659
= 590 577
imp 661 89
all 662
imp 663 89
= 556 326
= 560 326
imp 666 568
imp 665 667
imp 664 668
= 606 591
imp 670 89
all 671
imp 672 89
+ 596 208
= 674 357
+ 599 122
= 676 357
imp 677 182
imp 675 678
imp 673 679
all 680
+ 591 1
= 682 607
imp 683 89
all 684
imp 685 89
+ 612 326
= 687 380
imp 688 618
imp 686 689
all 690
all 691
spec 640 107 652
spec 692 17 693
spec 681 5 694
spec 669 1 695
mp 213 696 399
mp 216 697 399
mp 219 698 399
mp 182 660 699
refl 5
law 701
subst 564 5 1 700 702
refl 1
law 704
subst 563 1 5 703 705
refl 540
law 707
subst 562 5 1 706 708
= 1 583
refl 218
law 711
subst 710 218 208 399 712
subst 558 218 540 709 713
subst 557 208 540 714 399
mp 541 554 715
mp 539 399 716
intro 717
gen 718
mp 538 399 719
intro 720
dne 721
mp 37 399 722
intro 723
gen 724
mp 238 399 725
intro 726
dne 727
intro 728
mp 251 399 399
intro 730
intro 731
mp 253 399 732
intro 733
dne 734
mp 251 729 735
intro 736
mp 246 399 399
intro 738
intro 739
mp 253 399 740
intro 741
dne 742
mp 246 737 743
intro 744
mp 254 745 399
intro 746
mp 239 399 399
intro 748
intro 749
mp 241 399 750
intro 751
dne 752
mp 239 747 753
intro 754
mp 233 399 399
intro 756
intro 757
mp 241 399 758
intro 759
dne 760
mp 233 755 761
intro 762
mp 242 763 399
intro 764
intro 765
gen 766
gen 767
gen 768
gen 769
mp 260 536 770
intro 771
s 556
+ 773 1
= 774 556
imp 775 89
all 776
imp 777 89
spec 167 215 399
+ 583 1
= 780 556
imp 781 89
all 782
imp 783 89
= 774 583
imp 785 89
all 786
imp 787 89
* 577 107
+ 789 208
s 790
+ 791 1
* 577 17
+ 793 122
= 792 794
imp 795 89
all 796
imp 797 89
+ 794 1
= 799 5
imp 800 89
all 801
imp 802 89
= 792 5
imp 804 89
all 805
imp 806 89
imp 803 807
imp 798 808
* 591 122
+ 810 326
s 811
+ 812 1
= 813 17
imp 814 89
all 815
imp 816 89
= 813 5
imp 818 89
all 819
imp 820 89
imp 103 821
imp 817 822
all 823
s 215
spec 120 825 399
spec 824 218 826
spec 809 215 827
+ 555 209
+ 829 1
= 830 583
imp 831 89
all 832
imp 833 89
= 774 829
imp 835 89
all 836
imp 837 89
+ 789 577
= 792 839
imp 840 89
all 841
imp 842 89
+ 839 1
= 844 5
imp 845 89
all 846
imp 847 89
imp 848 807
imp 843 849
+ 214 206
spec 824 851 826
spec 850 218 852
+ 555 206
+ 854 1
= 855 829
imp 856 89
all 857
imp 858 89
= 774 854
imp 860 89
all 861
imp 862 89
+ 789 209
= 792 864
imp 865 89
all 866
imp 867 89
+ 864 1
= 869 5
imp 870 89
all 871
imp 872 89
imp 873 807
imp 868 874
+ 214 229
spec 824 876 826
spec 875 851 877
= 825 876
= 773 1
imp 880 807
spec 105 825 399
spec 881 876 882
= 1 854
addS 214 107
law 885
refl 876
law 887
subst 884 876 825 886 888
mp 879 883 889
mp 863 878 890
+ 555 1
= 892 555
imp 893 89
all 894
imp 895 89
+ 789 1
= 897 789
imp 898 89
all 899
imp 900 89
= 590 5
imp 902 89
all 903
imp 904 89
+ 789 5
= 869 906
imp 907 89
all 908
imp 909 89
imp 905 910
imp 901 911
+ 810 1
= 913 810
imp 914 89
all 915
imp 916 89
+ 810 17
+ 918 1
+ 810 5
= 919 920
imp 921 89
all 922
imp 923 89
imp 103 924
imp 917 925
all 926
* 607 208
+ 928 1
= 929 107
imp 930 89
all 931
imp 932 89
+ 928 17
+ 934 1
= 935 130
imp 936 89
all 937
imp 938 89
imp 103 939
imp 933 940
all 941
all 942
spec 139 214 399
spec 943 214 944
spec 927 229 945
spec 912 206 946
spec 92 214 399
mp 896 947 948
mp 213 949 399
mp 859 891 950
mp 838 853 951
+ 582 1
= 953 583
imp 954 89
all 955
imp 956 89
= 830 582
imp 958 89
all 959
imp 960 89
= 844 793
imp 962 89
all 963
imp 964 89
+ 793 1
= 966 5
imp 967 89
all 968
imp 969 89
imp 970 848
imp 965 971
+ 810 591
+ 973 1
= 974 17
imp 975 89
all 976
imp 977 89
= 974 5
imp 979 89
all 980
imp 981 89
imp 103 982
imp 978 983
all 984
spec 120 851 399
spec 985 217 986
spec 972 218 987
* 209 154
+ 989 1
= 990 582
imp 991 89
all 992
imp 993 89
= 830 989
imp 995 89
all 996
imp 997 89
* 577 229
= 844 999
imp 1000 89
all 1001
imp 1002 89
+ 999 1
= 1004 5
imp 1005 89
all 1006
imp 1007 89
imp 1008 848
imp 1003 1009
* 206 6
spec 985 1011 986
spec 1010 217 1012
= 851 1011
= 829 1
imp 1015 848
spec 105 851 399
spec 1016 1011 1017
= 1 989
mulS 206 5
law 1020
refl 1011
law 1022
subst 1019 1011 851 1021 1023
mp 1014 1018 1024
mp 998 1013 1025
= 590 209
imp 1027 89
all 1028
imp 1029 89
= 606 577
imp 1031 89
all 1032
imp 1033 89
= 317 5
imp 1035 89
all 1036
imp 1037 89
= 1004 596
imp 1039 89
all 1040
imp 1041 89
imp 1038 1042
imp 1034 1043
= 682 591
imp 1045 89
all 1046
imp 1047 89
* 591 17
+ 1049 1
= 1050 612
imp 1051 89
all 1052
imp 1053 89
imp 103 1054
imp 1048 1055
all 1056
+ 607 1
= 1058 107
imp 1059 89
all 1060
imp 1061 89
* 607 17
+ 1063 1
= 1064 143
imp 1065 89
all 1066
imp 1067 89
imp 103 1068
imp 1062 1069
all 1070
all 1071
spec 152 206 399
spec 1072 206 1073
spec 1057 6 1074
spec 1044 1 1075
spec 92 206 399
mp 1030 1076 1077
mp 190 1078 399
mp 994 1026 1079
mp 961 988 1080
= 218 218
spec 955 17 399
mp 1082 1083 712
intro 1084
mp 957 1081 1085
mp 834 952 1086
mp 788 828 1087
= 218 215
= 583 1
imp 1090 803
spec 105 218 399
spec 1091 215 1092
= 1 556
refl 215
law 1095
subst 1094 215 208 399 1096
subst 1090 208 215 1097 399
mp 1089 1093 1098
mp 784 1088 1099
mp 778 779 1100
intro 1101
imp 182 89
spec 204 1 399
spec 203 5 1104
mp 1103 1105 399
mp 190 1102 1106
intro 1107
dne 1108
intro 1109
intro 1110
intro 1111
gen 1112
gen 1113
gen 1114
gen 1115
gen 1116
gen 1117
mp 228 772 1118
intro 1119
imp 563 89
spec 193 1 399
spec 192 5 1122
imp 116 89
imp 1124 568
spec 184 5 399
spec 1125 1 1126
mp 178 1127 399
mp 182 1123 1128
imp 346 116
spec 105 5 399
spec 1130 1 1131
subst 563 1 5 399 705
mp 99 1132 1133
mp 103 399 1134
intro 1135
mp 1121 1129 1136
intro 1137
gen 1138
gen 1139
mp 205 1120 1140
intro 1141
= 155 17
imp 1143 89
all 1144
imp 1145 89
spec 167 5 399
= 317 17
imp 1148 89
all 1149
imp 1150 89
imp 103 1038
imp 1151 1152
= 207 17
imp 1154 89
all 1155
imp 1156 89
= 207 5
imp 1158 89
all 1159
imp 1160 89
imp 103 1161
imp 1157 1162
all 1163
spec 120 6 399
spec 1164 1 1165
spec 1153 5 1166
imp 346 89
imp 1168 1038
imp 116 1169
spec 193 5 399
spec 1170 1 1171
mp 103 1172 399
mp 186 1173 399
mp 190 1167 1174
mp 182 1175 399
mp 1146 1147 1176
intro 1177
dne 1178
intro 1179
intro 1180
gen 1181
gen 1182
mp 198 1142 1183
intro 1184
spec 176 1 399
mp 170 1186 399
= 207 107
imp 1188 89
all 1189
imp 1190 89
spec 1189 1 399
+ 206 5
= 1193 1
= 1 107
= 1 128
refl 130
law 1197
subst 1196 130 17 399 1198
refl 17
law 1200
subst 1195 17 130 1199 1201
= 1193 123
subst 564 5 171 399 702
+ 51 543
+ 107 171
+ 122 6
= 1 1207
= 1207 1
+ 51 1
+ 107 1210
+ 51 5
+ 122 1212
= 1213 1
+ 51 108
+ 122 5
+ 51 1216
= 1217 1210
= 123 542
spec 15 107 399
spec 1219 1 1220
refl 1215
law 1222
subst 1218 108 543 1221 1223
+ 122 1210
+ 51 123
= 1225 1226
+ 208 8
+ 208 1
+ 5 1229
= 1228 1230
all 1231
spec 34 107 399
spec 1232 51 1233
spec 1227 1 1234
subst 1214 1215 1205 1224 1235
= 1207 123
= 6 1
+ 1 51
spec 15 1 399
spec 14 51 1240
+ 5 51
= 1 1242
= 1242 1
+ 1 0
s 1245
+ 5 0
s 1247
= 1248 171
add0 1
law 1250
refl 1246
law 1252
subst 1249 1245 1 1251 1253
addS 1 0
law 1255
subst 1244 1246 171 1254 1256
refl 1239
law 1258
subst 1243 1239 171 1257 1259
subst 1238 1239 1210 1241 1260
refl 1206
law 1262
subst 1237 171 1210 1261 1263
subst 1209 1211 1205 1236 1264
subst 1208 1206 1205 1265 1263
+ 51 107
+ 1267 1
+ 51 122
+ 1269 5
= 1270 1
+ 1269 1
= 1272 1226
+ 1212 1
+ 51 8
= 1274 1275
all 1276
spec 23 51 399
spec 1277 107 1278
spec 1273 1 1279
subst 1271 1215 1205 1224 1280
= 1193 13
= 206 1
+ 107 51
spec 1219 51 1220
+ 122 51
= 1 1286
= 1286 1
+ 107 0
s 1289
+ 122 0
s 1291
= 1292 171
add0 107
law 1294
refl 1290
law 1296
subst 1293 1289 107 1295 1297
addS 107 0
law 1299
subst 1288 1290 229 1298 1300
refl 1284
law 1302
subst 1287 1284 229 1301 1303
subst 1283 1284 1267 1285 1304
refl 317
law 1306
subst 1282 229 1267 1305 1307
subst 1194 1268 1205 1281 1308
subst 1194 1205 1206 1266 1309
subst 1203 171 5 1204 1310
subst 1194 130 17 1202 1311
mp 1148 1192 1312
intro 1313
mp 1191 399 1314
intro 1315
gen 1316
mp 174 1187 1317
intro 1318
dne 1319
mp 1151 399 1320
intro 1321
= 107 1
= 107 108
subst 563 1 0 399 705
= 1 1289
+ 17 0
add0 17
law 1328
refl 1327
law 1330
subst 1326 1327 17 1329 1331
subst 1324 0 1 1325 1332
subst 1323 25 5 399 1333
mp 37 399 1334
intro 1335
dne 1336
mp 1151 399 1337
intro 1338
mp 170 1322 1339
intro 1340
dne 1341
mp 1151 399 1342
intro 1343
gen 1344
mp 102 399 1345
intro 1346
dne 1347
intro 1348
intro 1349
gen 1350
gen 1351
mp 194 1185 1352
intro 1353
imp 190 89
= 8 154
imp 1356 89
all 1357
imp 1358 89
imp 1355 1359
all 1360
imp 184 1361
all 1362
imp 97 89
= 8 0
imp 1365 89
all 1366
imp 1367 89
imp 1364 1368
all 1369
ind 184
spec 97 1 399
mp 97 399 1372
intro 1373
dne 1374
intro 1375
gen 1376
mp 1370 1371 1377
= 25 229
imp 1379 89
all 1380
imp 1381 89
= 8 206
imp 1383 89
all 1384
imp 1385 89
spec 161 1 399
spec 160 17 1387
= 123 5
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
= 8 122
imp 1394 89
all 1395
imp 1396 89
imp 1393 1397
spec 1398 1 399
= 207 6
imp 1400 89
all 1401
imp 1402 89
imp 1392 1403
spec 161 17 399
spec 1404 1 1405
mp 116 1406 399
subst 1161 171 5 1204 1407
mp 1151 399 1408
intro 1409
mp 1124 1399 1410
mp 568 1388 1411
subst 1386 171 5 1204 1412
mp 1382 399 1413
intro 1414
gen 1415
mp 174 1187 1416
intro 1417
dne 1418
mp 1359 399 1419
intro 1420
= 8 229
imp 1422 89
all 1423
imp 1424 89
spec 97 6 399
subst 1425 0 1 1325 1426
mp 1359 399 1427
intro 1428
mp 170 1421 1429
intro 1430
dne 1431
intro 1432
gen 1433
intro 1434
gen 1435
mp 1363 1378 1436
mp 185 1354 1437
intro 1438
= 171 0
imp 1440 89
= 6 171
imp 1442 89
all 1443
imp 1444 89
imp 1441 1445
imp 176 1446
all 1447
= 0 0
imp 1449 89
= 0 171
imp 1451 89
all 1452
imp 1453 89
imp 1450 1454
ind 176
refl 0
law 1457
mp 1449 399 1458
intro 1459
dne 1460
intro 1461
mp 1455 1456 1462
= 171 171
spec 1443 1 399
refl 171
law 1466
mp 1464 1465 1467
intro 1468
intro 1469
intro 1470
gen 1471
mp 1448 1463 1472
mp 177 1439 1473
intro 1474
nz 1
law 1476
+ 5 171
= 1478 1247
+ 1 6
= 1480 1245
= 6 0
imp 1481 1482
+ 1 154
= 1484 13
= 154 5
imp 1485 1486
all 1487
spec 46 171 399
spec 1488 0 1489
spec 1483 5 1490
+ 17 6
= 1492 1
+ 154 5
= 1494 1
= 1 1327
add0 5
law 1497
refl 1247
law 1499
subst 1496 1247 5 1498 1500
subst 1495 5 1247 1501 399
+ 51 13
= 1 1494
+ 51 17
+ 1505 5
= 1506 1
+ 51 18
= 1508 1210
= 25 42
spec 15 5 399
spec 1510 1 1511
refl 1275
law 1513
subst 1509 8 13 1512 1514
+ 1505 1
+ 51 25
= 1516 1517
spec 1277 5 1278
spec 1518 1 1519
subst 1507 1275 1503 1515 1520
= 1494 13
= 154 1
spec 1510 51 1511
+ 17 51
= 1 1525
= 1525 1
s 1327
= 1528 171
refl 1248
law 1530
subst 1529 1247 5 1498 1531
addS 5 0
law 1533
subst 1527 1248 6 1532 1534
refl 1242
law 1536
subst 1526 1242 6 1535 1537
subst 1523 1242 1212 1524 1538
refl 7
law 1540
subst 1522 6 1212 1539 1541
subst 1495 1274 1503 1521 1542
subst 1504 7 1503 1543 1541
+ 5 1210
+ 17 1212
= 1546 1
+ 17 1210
= 1548 1517
+ 107 8
+ 5 108
= 1550 1551
all 1552
spec 34 5 399
spec 1553 51 1554
spec 1549 1 1555
subst 1547 1275 1503 1515 1556
= 1492 25
refl 1478
law 1559
subst 1558 171 1210 1261 1560
subst 1493 1545 1503 1557 1561
subst 1493 1503 7 1544 1562
subst 1493 7 1247 1502 1563
mp 1479 1491 1564
mp 1440 1477 1565
mp 89 399 1566
intro 1567
gen 1568
mp 165 399 1569
intro 1570
dne 1571
intro 1572
gen 1573
mp 168 1475 1574
intro 1575
= 317 154
imp 1577 89
all 1578
imp 1579 89
spec 1578 1 399
+ 229 5
= 1582 171
= 1 130
refl 25
law 1585
subst 1584 25 5 399 1586
subst 564 5 25 1587 702
= 1582 1
+ 51 42
s 25
s 130
= 1 1592
= 1592 1
+ 42 51
+ 5 107
+ 1596 51
= 1597 1
+ 1 1505
= 1545 1275
spec 34 1 399
spec 33 51 1601
spec 1600 17 1602
+ 1 1525
+ 5 1284
= 1605 8
= 108 543
spec 15 17 399
spec 1607 51 1608
refl 1604
law 1610
subst 1606 1525 1505 1609 1611
+ 1596 1
= 1613 1551
spec 23 1 399
spec 22 17 1615
spec 1614 51 1616
subst 1598 1604 1599 1612 1617
subst 1598 1599 1590 1603 1618
s 42
= 1 1597
+ 42 0
s 1622
+ 1596 0
s 1624
= 1625 171
add0 42
law 1627
refl 1623
law 1629
subst 1626 1622 42 1628 1630
addS 42 0
law 1632
subst 1598 1623 1620 1631 1633
refl 1595
law 1635
subst 1621 1595 1620 1634 1636
= 1592 171
spec 1607 1 1608
refl 1591
law 1640
subst 1638 25 42 1639 1641
subst 1594 1620 1595 1637 1642
subst 1594 1595 1590 1619 1643
subst 1593 1591 1590 1644 1641
+ 1267 5
= 1646 1
+ 51 130
= 1648 1210
refl 1517
law 1650
subst 1649 25 42 1639 1651
= 1268 1215
spec 1277 17 1278
spec 1653 1 1654
subst 1647 1517 1590 1652 1655
= 1582 13
= 229 1
= 1 1284
= 1284 1
= 1290 171
refl 1528
law 1662
subst 1661 1327 17 1329 1663
addS 17 0
law 1665
subst 1660 1528 154 1664 1666
refl 1525
law 1668
subst 1659 1525 154 1667 1669
subst 1658 1525 1505 1609 1670
refl 155
law 1672
subst 1657 154 1505 1671 1673
subst 1589 1516 1590 1656 1674
subst 1589 1590 1591 1645 1675
subst 1583 25 5 1588 1676
mp 156 1581 1677
intro 1678
mp 1580 399 1679
intro 1680
gen 1681
mp 102 399 1682
intro 1683
dne 1684
intro 1685
gen 1686
gen 1687
mp 162 1576 1688
intro 1689
* 208 107
+ 1691 1
= 1692 141
imp 1693 89
all 1694
imp 1695 89
* 326 122
+ 1697 1
= 1698 1691
imp 1699 89
all 1700
imp 1701 89
* 5 107
* 122 1
+ 1703 1704
+ 1691 1705
= 1706 141
spec 1700 1705 399
* 17 122
+ 1709 64
+ 1697 1710
* 1 107
= 1711 1712
+ 208 5
+ 326 17
= 1 1715
refl 1714
law 1717
subst 1716 1714 122 399 1718
subst 508 122 1714 1719 510
* 1715 5
+ 1709 1721
+ 1697 1722
* 1715 1
= 1723 1724
= 1 1216
refl 108
law 1727
subst 1726 108 17 399 1728
subst 1195 17 108 1729 1201
= 1723 1
* 1 208
* 107 208
+ 1703 1733
+ 1732 1734
+ 64 1735
* 1714 108
* 1715 1216
= 1 1738
= 1738 1
+ 5 208
* 1741 543
+ 17 326
+ 5 122
* 1743 1744
= 1745 1
+ 64 1703
+ 1732 1733
+ 1747 1748
* 5 17
+ 1750 1709
* 5 326
* 122 326
+ 1752 1753
+ 1751 1754
= 1755 1
+ 1703 1748
+ 64 1757
+ 1709 1754
+ 1750 1759
+ 1750 1
= 1760 1761
+ 1752 1
+ 1709 1763
+ 1709 1
+ 1752 1765
= 1764 1766
+ 1733 8
+ 1733 1
+ 5 1769
= 1768 1770
all 1771
spec 34 1703 399
spec 1772 1732 1773
spec 1767 1733 1774
refl 1758
law 1776
subst 1762 1757 1735 1775 1777
+ 1751 1
+ 1750 1765
= 1779 1780
* 17 107
+ 1782 5
+ 1783 1
+ 1782 8
= 1784 1785
all 1786
spec 23 64 399
spec 1787 1703 1788
spec 1781 1748 1789
subst 1756 1758 1736 1778 1790
* 5 543
* 208 543
+ 1792 1793
* 17 1744
* 326 1744
+ 1795 1796
= 1797 1
+ 1747 1793
+ 1751 1796
= 1800 1779
= 1796 1
* 208 1
+ 1803 1691
* 326 5
+ 1805 1697
= 1806 1
+ 1732 1691
+ 1752 1697
= 1809 1763
* 326 1
* 1 326
= 1811 1812
spec 66 208 399
spec 1813 107 1814
refl 1808
law 1816
subst 1810 1691 1733 1815 1817
+ 1 1697
= 1806 1819
spec 1813 1 1814
refl 1804
law 1822
subst 1820 1803 1732 1821 1823
subst 1807 1808 1748 1818 1824
* 326 8
+ 1805 1811
= 1826 1827
* 357 8
* 357 5
* 357 1
+ 1830 1831
= 1829 1832
all 1833
spec 74 208 399
spec 1834 1 1835
spec 1828 107 1836
subst 1802 1804 1748 1825 1837
refl 1799
law 1839
subst 1801 1793 1748 1838 1840
+ 1 1796
= 1797 1842
= 1795 1
+ 59 1703
+ 69 1709
+ 1 1709
= 1846 1847
* 1 17
= 70 1849
spec 66 5 399
spec 1850 1 1851
refl 1845
law 1853
subst 1848 59 64 1852 1854
* 107 8
* 107 1
+ 143 1857
= 1856 1858
all 1859
spec 74 5 399
spec 1860 1 1861
spec 72 107 1862
subst 1844 1845 1747 1855 1863
refl 1794
law 1865
subst 1843 1792 1747 1864 1866
subst 1798 1799 1749 1841 1867
* 1743 1
+ 70 1811
= 1869 1870
* 130 1
+ 1857 59
= 1872 1873
all 1874
spec 80 5 399
spec 1875 208 1876
spec 1871 543 1877
subst 1746 1794 1749 1868 1878
subst 1746 1749 1736 1791 1879
* 1741 108
* 1743 1216
= 1882 1869
refl 1881
law 1884
subst 1883 108 543 1221 1885
* 1 1216
= 1738 1887
+ 326 1
+ 1 326
= 1889 1890
spec 15 208 399
spec 1891 5 1892
refl 1737
law 1894
subst 1888 1714 1741 1893 1895
subst 1740 1881 1742 1886 1896
subst 1740 1742 1736 1880 1897
subst 1739 1737 1736 1898 1895
+ 1732 1703
+ 64 1900
+ 1733 1901
+ 1752 1709
+ 1750 1903
+ 1753 1904
= 1905 1
+ 1733 1900
+ 64 1907
+ 1753 1903
+ 1750 1909
= 1910 1761
= 1909 1
+ 1733 1703
+ 1732 1913
+ 1753 1709
+ 1752 1915
= 1916 1763
+ 1753 1
+ 1 1753
= 1918 1919
spec 15 1733 399
spec 1920 1703 1921
refl 1914
law 1923
subst 1917 1913 1734 1922 1924
+ 1753 1763
+ 1752 1918
= 1926 1927
* 208 357
+ 1929 8
+ 1929 1
+ 5 1931
= 1930 1932
all 1933
spec 34 1733 399
spec 1934 1732 1935
spec 1928 1703 1936
subst 1912 1914 1735 1925 1937
refl 1908
law 1939
subst 1911 1907 1735 1938 1940
+ 1753 1761
+ 1750 1918
= 1942 1943
spec 1934 64 1935
spec 1944 1900 1945
subst 1906 1908 1736 1941 1946
* 1714 1
+ 1703 1948
+ 1733 1949
+ 1753 1722
= 1951 1918
= 1722 1
+ 64 1732
+ 1703 1954
+ 1750 1752
+ 1709 1956
= 1957 1
+ 1703 1732
+ 64 1959
+ 1709 1752
+ 1750 1961
= 1962 1761
= 1765 1847
spec 15 1703 399
spec 1964 1732 1965
refl 1960
law 1967
subst 1963 1959 1900 1966 1968
+ 1709 1761
= 1970 1780
spec 1772 64 1773
spec 1971 1732 1972
subst 1958 1960 1901 1969 1973
= 1722 1765
= 1721 1
* 1741 1
* 1743 5
= 1978 1
+ 59 1803
+ 69 1805
= 1981 1
+ 64 1803
+ 1750 1805
= 1984 1761
refl 1983
law 1986
subst 1985 1803 1732 1821 1987
+ 1 1805
= 1981 1989
refl 1980
law 1991
subst 1990 59 64 1852 1992
subst 1982 1983 1954 1988 1993
spec 1871 1 1877
subst 1979 1980 1954 1994 1995
= 1721 64
refl 1948
law 1998
subst 1997 1714 1741 1893 1999
subst 1976 1977 1954 1996 2000
refl 1949
law 2002
subst 1975 1948 1954 2001 2003
subst 1953 1955 1901 1974 2004
refl 1950
law 2006
subst 1952 1949 1901 2005 2007
+ 1 1722
= 1723 2009
+ 1691 1949
refl 2011
law 2012
subst 2010 1691 1733 1815 2013
subst 1731 1950 1902 2008 2014
subst 1731 1902 1736 1947 2015
subst 1731 1736 1737 1899 2016
subst 1725 108 17 1730 2017
subst 1713 1714 122 1720 2018
mp 1707 1708 2019
intro 2020
mp 1702 399 2021
intro 2022
gen 2023
mp 111 399 2024
intro 2025
dne 2026
mp 1696 399 2027
intro 2028
gen 2029
mp 126 399 2030
intro 2031
dne 2032
intro 2033
intro 2034
gen 2035
gen 2036
gen 2037
gen 2038
mp 153 1690 2039
intro 2040
+ 208 107
+ 2042 1
= 2043 128
imp 2044 89
all 2045
imp 2046 89
+ 326 122
+ 2048 1
= 2049 2042
imp 2050 89
all 2051
imp 2052 89
+ 2042 8
= 2054 128
spec 2051 8 399
+ 2048 18
= 2057 543
+ 1715 1
= 2057 2059
= 2057 1
+ 107 208
+ 5 2062
+ 1 2063
+ 1714 108
+ 1715 1216
= 1 2066
= 2066 1
+ 1741 543
+ 1743 1744
= 2070 1
+ 1 2062
+ 5 2072
spec 1553 1 1554
spec 32 2062 2074
+ 208 543
+ 5 2076
+ 326 1744
+ 17 2078
= 2079 25
= 2078 1
+ 1 2042
+ 5 2048
= 2083 8
spec 1891 107 1892
refl 2082
law 2086
subst 2084 2042 2062 2085 2087
+ 326 8
+ 5 1889
= 2089 2090
+ 357 8
+ 357 1
+ 5 2093
= 2092 2094
all 2095
spec 34 208 399
spec 2096 1 2097
spec 2091 107 2098
subst 2081 2082 2072 2088 2099
refl 2077
law 2101
subst 2080 2076 2072 2100 2102
+ 1743 1
+ 17 1889
= 2104 2105
+ 130 1
= 2107 1550
all 2108
spec 23 5 399
spec 2109 208 2110
spec 2106 543 2111
subst 2071 2077 2073 2103 2112
subst 2071 2073 2064 2075 2113
+ 1741 108
+ 1743 1216
= 2116 2104
refl 2115
law 2118
subst 2117 108 543 1221 2119
+ 1 1216
= 2066 2121
refl 2065
law 2123
subst 2122 1714 1741 1893 2124
subst 2068 2115 2069 2120 2125
subst 2068 2069 2064 2114 2126
subst 2067 2065 2064 2127 2124
+ 2062 13
+ 122 326
+ 5 17
+ 2130 2131
= 2132 1
+ 1 1741
+ 107 2134
+ 5 1743
+ 122 2136
= 2137 1
+ 107 1741
+ 1 2139
+ 122 1743
+ 5 2141
= 2142 8
+ 122 25
+ 17 123
= 2144 2145
spec 1232 5 1233
spec 2146 208 2147
refl 2140
law 2149
subst 2143 2139 2063 2148 2150
+ 122 8
+ 5 123
= 2152 2153
spec 1232 1 1233
spec 2154 1741 2155
subst 2138 2140 2064 2151 2156
+ 208 13
+ 107 2158
+ 326 2131
+ 122 2160
= 2161 123
= 2160 1
+ 1 1714
+ 5 1715
= 2165 8
refl 2164
law 2167
subst 2166 1714 1741 1893 2168
spec 2091 5 2098
subst 2163 2164 2134 2169 2170
refl 2159
law 2172
subst 2162 2158 2134 2171 2173
+ 2130 1
+ 122 1889
= 2175 2176
+ 1714 1
= 2178 1228
all 2179
spec 23 107 399
spec 2180 208 2181
spec 2177 13 2182
subst 2133 2159 2135 2174 2183
subst 2133 2135 2064 2157 2184
+ 2062 8
+ 2130 18
= 2187 2175
refl 2186
law 2189
subst 2188 8 13 1512 2190
+ 1 18
= 2057 2192
refl 2054
law 2194
subst 2193 2042 2062 2085 2195
subst 2061 2186 2129 2191 2196
subst 2061 2129 2064 2185 2197
subst 2061 2064 2065 2128 2198
subst 2060 108 17 1730 2199
subst 2058 1714 122 1720 2200
mp 2055 2056 2201
intro 2202
mp 2053 399 2203
intro 2204
gen 2205
mp 111 399 2206
intro 2207
dne 2208
mp 2047 399 2209
intro 2210
gen 2211
mp 126 399 2212
intro 2213
dne 2214
intro 2215
intro 2216
gen 2217
gen 2218
gen 2219
gen 2220
mp 140 2041 2221
intro 2222
= 123 17
imp 2224 89
all 2225
imp 2226 89
= 1229 107
imp 2228 89
all 2229
imp 2230 89
= 2152 17
spec 2229 8 399
+ 208 18
= 2234 1
= 2234 13
= 1 122
+ 208 17
= 1 2238
refl 1216
law 2240
subst 2239 1216 107 399 2241
refl 107
law 2243
subst 2237 107 1216 2242 2244
+ 1 1744
+ 1216 1
+ 2238 5
= 1 2248
= 2248 1
+ 1744 1
+ 17 208
+ 2252 5
= 2253 1
+ 5 542
spec 32 122 2074
+ 17 1714
= 2257 25
= 1229 547
spec 15 122 399
spec 2259 1 2260
refl 2153
law 2262
subst 2258 123 542 2261 2263
+ 2252 1
+ 17 1229
= 2265 2266
spec 2109 122 2110
spec 2267 1 2268
subst 2254 2153 2255 2264 2269
subst 2254 2255 2246 2256 2270
= 2248 13
spec 2259 5 2260
refl 2247
law 2274
subst 2272 1216 1744 2273 2275
subst 2250 2251 2246 2271 2276
subst 2249 2247 2246 2277 2275
+ 122 13
+ 208 2131
= 2280 1
+ 5 2238
= 2282 8
refl 2121
law 2284
subst 2283 1216 1744 2273 2285
all 2091
spec 34 122 399
spec 2287 1 2288
spec 1231 5 2289
subst 2281 2121 2246 2286 2290
= 2234 1229
refl 2152
law 2293
subst 2292 8 13 1512 2294
subst 2235 2279 2246 2291 2295
subst 2235 2246 2247 2278 2296
subst 2236 1216 107 2245 2297
subst 2235 108 17 1730 2298
mp 2232 2233 2299
intro 2300
mp 2231 399 2301
intro 2302
gen 2303
mp 111 399 2304
intro 2305
dne 2306
mp 2227 399 2307
intro 2308
gen 2309
mp 111 399 2310
intro 2311
dne 2312
intro 2313
intro 2314
gen 2315
gen 2316
gen 2317
mp 121 2223 2318
intro 2319
= 1247 1
spec 101 0 399
= 1327 1
subst 2323 5 1 399 1498
mp 2321 2322 2324
intro 2325
intro 2326
gen 2327
gen 2328
mp 106 2320 2329
intro 2330
spec 95 1 399
spec 3 1 399
mp 3 2332 2333
intro 2334
gen 2335
mp 98 2331 2336
intro 2337
= 1245 1
spec 90 0 399
mp 2339 2340 1251
intro 2341
gen 2342
mp 93 2338 2343
intro 2344
* 69 171
* 5 171
* 17 2347
= 2346 2348
imp 84 2349
all 2350
* 59 0
* 1 0
* 5 2353
= 2352 2354
ind 84
* 69 0
= 2357 1
= 0 1
* 5 0
* 17 0
= 2361 70
= 1 2360
mul0 1
law 2364
refl 2353
law 2366
subst 2363 2353 0 2365 2367
refl 2360
law 2369
subst 2362 0 2353 2368 2370
= 1 2361
mul0 5
law 2373
subst 2372 2360 0 2374 2370
subst 2359 2360 2354 2371 2375
mul0 59
law 2377
subst 2358 0 2354 2376 2378
mp 2355 2356 2379
* 107 17
* 2381 6
= 2382 1
+ 82 69
* 2381 5
+ 2385 2381
= 2386 1
+ 83 69
* 107 69
+ 2389 2381
= 2390 1
+ 59 5
* 17 2392
+ 69 17
* 107 2394
= 2395 1857
* 17 6
= 1 2397
mulS 5 1
law 2399
refl 2347
law 2401
subst 2398 2347 2392 2400 2402
refl 2393
law 2404
subst 2396 2392 2347 2403 2405
= 1 2395
+ 69 1
* 107 2408
+ 2389 1857
= 2409 2410
* 122 8
* 122 5
+ 2413 1704
= 2412 2414
all 2415
spec 74 17 399
spec 2416 59 2417
spec 2411 5 2418
subst 2407 2393 2388 2419 2405
subst 2391 2393 2348 2406 2420
+ 1 2381
= 2386 2422
refl 2384
law 2424
subst 2423 82 83 399 2425
subst 2387 2388 2348 2421 2426
mulS 69 1
law 2428
subst 2383 2384 2348 2427 2429
intro 2430
gen 2431
mp 2351 2380 2432
gen 2433
gen 2434
mp 87 2345 2435
intro 2436
+ 107 17
* 2438 5
= 2439 1
* 1 18
* 5 2438
= 2442 1
+ 1849 64
+ 1703 1750
= 2445 1
+ 70 64
+ 143 1750
+ 143 1
= 2448 2449
spec 66 1 399
spec 65 5 2451
refl 2447
law 2453
subst 2450 64 59 2452 2454
+ 1 1750
= 2445 2456
spec 65 17 2451
refl 2444
law 2459
subst 2457 1849 70 2458 2460
subst 2446 2447 77 2455 2461
* 5 108
+ 1703 59
= 2463 2464
spec 74 1 399
spec 73 17 2466
spec 2465 5 2467
subst 2443 2444 77 2462 2468
* 2438 1
* 1 2438
= 2470 2471
spec 66 18 399
spec 2472 1 2473
subst 2440 2441 77 2469 2474
gen 2475
gen 2476
gen 2477
mp 81 2437 2478
intro 2479
* 17 1478
* 17 171
+ 69 2482
= 2481 2483
imp 72 2484
all 2485
* 5 1245
+ 59 2360
= 2487 2488
ind 72
* 17 1247
= 2491 1
= 69 1
+ 59 0
+ 69 0
= 2495 2408
refl 2494
law 2497
subst 2496 0 2360 2375 2498
= 1 2495
add0 59
law 2501
subst 2500 2494 59 2502 2498
subst 2493 2494 2488 2499 2503
= 2491 70
refl 2487
law 2506
subst 2505 1245 1 1251 2507
subst 2492 59 2488 2504 2508
mp 2489 2490 2509
* 107 1492
= 2511 1
* 17 9
s 18
* 107 2514
= 2515 1
+ 68 17
* 107 18
+ 2518 107
= 2519 1
+ 71 17
+ 2381 143
+ 2522 107
= 2523 1
+ 70 17
+ 69 2525
+ 143 107
+ 2381 2527
+ 2381 1
= 2528 2529
* 107 6
= 1 2531
mulS 17 1
law 2533
refl 2482
law 2535
subst 2532 2482 2525 2534 2536
refl 2526
law 2538
subst 2530 2525 2482 2537 2539
+ 2522 1
+ 2381 2449
= 2541 2542
* 122 107
+ 2544 5
+ 2545 1
+ 2544 8
= 2546 2547
all 2548
spec 23 69 399
spec 2549 70 2550
spec 2543 17 2551
subst 2524 2526 2483 2540 2552
= 2519 543
refl 2517
law 2555
subst 2554 68 71 399 2556
subst 2520 2521 2483 2553 2557
mulS 17 8
law 2559
subst 2516 2517 2483 2558 2560
= 2511 1857
addS 5 1
law 2563
refl 2481
law 2565
subst 2562 1478 9 2564 2566
subst 2512 2513 2483 2561 2567
intro 2568
gen 2569
mp 2486 2510 2570
gen 2571
gen 2572
mp 75 2480 2573
intro 2574
* 171 5
= 2347 2576
imp 65 2577
all 2578
= 2353 48
ind 65
= 2360 1
* 0 5
= 1 2583
spec 49 1 399
refl 48
law 2586
subst 2584 48 0 2585 2587
subst 2582 0 48 2588 2365
mp 2580 2581 2589
= 2397 1
= 2394 1
+ 64 5
* 6 17
= 1 2594
spec 62 1 399
spec 61 5 2596
refl 2576
law 2598
subst 2595 2576 2593 2597 2599
= 2394 42
refl 2392
law 2602
subst 2601 59 64 399 2603
subst 2592 2593 2576 2600 2604
subst 2591 2392 2576 2605 2400
intro 2606
gen 2607
mp 2579 2590 2608
gen 2609
mp 67 2575 2610
intro 2611
* 6 171
+ 2347 171
= 2613 2614
imp 61 2615
all 2616
* 171 0
+ 2353 0
= 2618 2619
ind 61
* 6 0
= 2622 1
+ 2360 0
= 1 2624
add0 2353
law 2626
refl 2619
law 2628
subst 2625 2619 2353 2627 2629
subst 2359 2353 2619 2630 2368
mul0 171
law 2632
subst 2623 0 2619 2631 2633
mp 2620 2621 2634
* 154 6
= 2636 1
+ 58 6
* 154 5
+ 2639 154
= 2640 1
+ 60 6
+ 69 5
+ 2643 154
= 2644 1
+ 60 5
s 2646
+ 2643 17
s 2648
= 2649 1
+ 2392 1
s 2651
+ 2394 5
s 2653
= 2654 1
+ 2392 171
+ 2394 6
= 2657 1480
refl 2656
law 2659
subst 2658 2392 2347 2403 2660
= 1 2657
addS 2392 1
law 2663
subst 2662 2656 2652 2664 2660
subst 2655 2656 2614 2661 2665
= 2649 171
+ 2643 1
+ 2408 5
= 2668 2669
+ 2381 5
+ 2671 1
+ 2529 5
= 2672 2673
all 2674
spec 29 59 399
spec 2675 1 2676
spec 2670 5 2677
refl 2647
law 2679
subst 2667 2646 2651 2678 2680
subst 2650 2652 2614 2666 2681
addS 60 5
law 2683
subst 2645 2647 2614 2682 2684
= 2640 1484
refl 2638
law 2687
subst 2686 58 60 399 2688
subst 2641 2642 2614 2685 2689
mulS 6 1
law 2691
subst 2637 2638 2614 2690 2692
intro 2693
gen 2694
mp 2617 2635 2695
gen 2696
mp 63 2612 2697
intro 2698
* 51 171
= 2700 171
imp 56 2701
all 2702
* 51 0
= 2704 0
ind 56
mul0 51
law 2707
mp 2705 2706 2708
* 51 6
= 2710 1
+ 55 51
* 51 5
+ 2713 51
= 2714 1
+ 55 0
s 2716
+ 2713 0
s 2718
= 2719 1
s 55
s 2713
= 2722 171
refl 2721
law 2724
subst 2723 55 1 399 2725
= 2719 171
add0 55
law 2728
refl 2717
law 2730
subst 2727 2716 55 2729 2731
subst 2720 2721 171 2726 2732
addS 55 0
law 2734
subst 2715 2717 171 2733 2735
mulS 51 1
law 2737
subst 2711 2712 171 2736 2738
intro 2739
gen 2740
mp 2703 2709 2741
mp 57 2699 2742
intro 2743
* 5 51
= 2745 1
+ 2353 1
+ 2360 5
= 2748 1
= 2748 13
refl 2747
law 2751
subst 2750 2353 0 2365 2752
subst 2749 2 1 2333 2753
mulS 1 0
law 2755
subst 2746 2747 1 2754 2756
gen 2757
mp 54 2744 2758
intro 2759
* 0 171
= 2761 0
imp 49 2762
all 2763
* 0 0
= 2765 0
ind 49
mul0 0
law 2768
mp 2766 2767 2769
* 0 6
= 2771 1
+ 48 0
+ 2583 0
= 2774 1
add0 48
law 2776
subst 2775 48 0 399 2777
mulS 0 1
law 2779
subst 2772 2773 0 2778 2780
intro 2781
gen 2782
mp 2764 2770 2783
mp 50 2760 2784
intro 2785
= 108 25
imp 2787 539
= 123 8
= 122 5
imp 2789 2790
all 2791
spec 40 17 399
spec 2792 5 2793
spec 2788 1 2794
= 130 1
= 1596 1
spec 14 5 1240
subst 2797 13 8 2798 399
subst 2796 42 8 2799 1639
mp 36 2795 2800
intro 2801
gen 2802
gen 2803
gen 2804
mp 47 2786 2805
intro 2806
+ 17 171
= 2808 1478
imp 2809 37
imp 38 2810
all 2811
= 1247 1245
imp 2813 99
ind 38
subst 2323 1245 1 1251 399
subst 346 1247 1 2816 1501
intro 2817
mp 2814 2815 2818
= 1591 9
inj 25 8
law 2821
+ 107 6
= 2823 1
subst 2824 1478 9 2564 399
= 1 2823
addS 17 1
law 2827
refl 2808
law 2829
subst 2826 2808 1591 2828 2830
subst 1594 2808 9 2825 2831
mp 2820 2822 2832
mp 36 399 2833
intro 2834
intro 2835
gen 2836
mp 2812 2819 2837
gen 2838
gen 2839
mp 41 2807 2840
intro 2841
+ 107 18
= 2843 1
+ 2438 5
= 2845 1
+ 2131 1
+ 17 107
+ 2848 1
+ 17 108
= 2849 2850
spec 2109 17 2110
spec 2851 1 2852
= 2845 13
spec 1607 5 1608
refl 19
law 2856
subst 2854 18 2131 2855 2857
subst 2846 2847 31 2853 2858
= 1 2845
+ 2438 1
+ 107 25
= 2861 2862
= 2247 2152
all 2864
spec 23 17 399
spec 2865 5 2866
spec 2863 1 2867
subst 2860 19 20 2868 2857
subst 2844 19 31 2859 2869
gen 2870
gen 2871
gen 2872
mp 35 2842 2873
intro 2874
+ 17 13
+ 130 17
= 1 2877
spec 2865 1 2866
spec 2108 5 2879
refl 26
law 2881
subst 2878 26 2876 2880 2882
= 2843 108
refl 20
law 2885
subst 2884 8 13 1512 2886
subst 2844 2876 26 2883 2887
subst 2846 20 26 2888 2868
gen 2889
gen 2890
gen 2891
mp 30 2875 2892
intro 2893
+ 18 171
+ 17 1478
= 2895 2896
imp 21 2897
all 2898
+ 8 0
+ 5 1245
= 2900 2901
ind 21
+ 18 0
= 2904 1
= 18 25
= 1 1247
refl 1245
law 2908
subst 2907 1245 1 1251 2909
refl 8
law 2911
subst 2906 1 1245 2910 2912
add0 8
law 2914
subst 2905 8 2901 2913 2915
mp 2902 2903 2916
+ 2438 6
= 2918 1
s 19
s 2845
= 2921 1
s 20
s 2843
= 2924 1
+ 17 9
+ 107 2514
= 2927 108
= 1 1492
subst 2929 1478 9 2564 1560
refl 2926
law 2931
subst 2928 9 1478 2930 2932
= 1 2927
addS 17 8
law 2935
subst 2934 2926 2923 2936 2932
subst 2925 2926 2896 2933 2937
= 2921 171
refl 2920
law 2940
subst 2939 19 20 399 2941
subst 2922 2923 2896 2938 2942
addS 18 1
law 2944
subst 2919 2920 2896 2943 2945
intro 2946
gen 2947
mp 2899 2917 2948
gen 2949
gen 2950
mp 24 2894 2951
intro 2952
+ 171 5
= 1478 2954
imp 14 2955
all 2956
= 1245 2
ind 14
+ 0 5
= 1 2960
refl 2
law 2962
subst 2961 2 1 2333 2963
subst 2321 1 2 2964 1251
mp 2958 2959 2965
= 2514 1
s 13
+ 6 17
= 1 2969
spec 11 1 399
spec 10 5 2971
refl 2954
law 2973
subst 2970 2954 2968 2972 2974
= 2514 171
refl 9
law 2977
subst 2976 8 13 399 2978
subst 2967 2968 2954 2975 2979
subst 1493 9 2954 2980 2564
intro 2981
gen 2982
mp 2957 2966 2983
gen 2984
mp 16 2953 2985
intro 2986
+ 6 171
s 1478
= 2988 2989
imp 10 2990
all 2991
+ 171 0
= 2993 1246
ind 10
+ 6 0
= 2996 1
subst 1442 1 1245 2910 1467
add0 171
law 2999
subst 2997 171 1246 2998 3000
mp 2994 2995 3001
+ 154 6
= 3003 1
s 7
s 1494
= 3006 1
s 9
s 2514
= 3009 171
refl 3008
law 3011
subst 3010 9 1478 2930 3012
= 3006 171
refl 3005
law 3015
subst 3014 7 9 399 3016
subst 3007 3008 2989 3013 3017
addS 6 1
law 3019
subst 3004 3005 2989 3018 3020
intro 3021
gen 3022
mp 2992 3002 3023
gen 3024
mp 12 2987 3025
intro 3026
+ 0 171
= 3028 171
imp 3 3029
all 3030
+ 0 0
= 3032 0
ind 3
add0 0
law 3035
mp 3033 3034 3036
+ 0 6
= 3038 1
s 2
s 2960
= 3041 171
refl 3040
law 3043
subst 3042 2 1 399 3044
addS 0 1
law 3046
subst 3039 3040 171 3045 3047
intro 3048
gen 3049
mp 3031 3037 3050
mp 4 3027 3051"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)) → False)) → False) → False)) → False) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n4)))) → (n3 = n4)))))))) :=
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
