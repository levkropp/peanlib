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
  peanis_table% "v n3
v n1
* 0 1
s 2
v n0
+ 3 4
v n2
* 6 1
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
* 122 17
+ 128 1
* 107 5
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
s 17
+ 141 1
= 142 6
imp 143 89
all 144
imp 145 89
imp 103 146
all 147
all 148
= 7 5
imp 150 89
all 151
imp 152 89
imp 153 89
all 154
= 1 0
imp 156 89
s 1
= 5 158
imp 159 89
all 160
imp 161 89
imp 157 162
all 163
imp 103 89
= 8 17
imp 166 89
all 167
imp 168 89
imp 165 169
all 170
all 171
imp 99 89
= 142 5
imp 174 89
all 175
imp 176 89
imp 173 177
imp 103 178
all 179
all 180
= 7 17
imp 182 89
all 183
imp 184 89
imp 165 185
all 186
all 187
= 25 107
imp 189 89
all 190
imp 191 89
imp 192 89
imp 116 89
= 7 107
imp 195 89
all 196
imp 197 89
imp 194 198
hyp
spec 187 5 200
spec 199 17 201
s 130
+ 203 1
= 204 130
imp 205 89
all 206
imp 207 89
spec 154 70 200
+ 69 1
= 210 130
imp 211 89
all 212
imp 213 89
= 204 69
imp 215 89
all 216
imp 217 89
s 128
+ 219 1
* 107 17
= 220 221
imp 222 89
all 223
imp 224 89
+ 221 1
= 226 5
imp 227 89
all 228
imp 229 89
= 220 5
imp 231 89
all 232
imp 233 89
imp 230 234
imp 225 235
v n5
* 237 107
s 238
+ 239 1
= 240 17
imp 241 89
all 242
imp 243 89
= 240 5
imp 245 89
all 246
imp 247 89
imp 103 248
imp 244 249
all 250
s 70
spec 120 252 200
spec 251 59 253
spec 236 70 254
mp 218 255 200
= 108 122
imp 257 89
all 258
imp 259 89
* 122 5
= 226 261
imp 262 89
all 263
imp 264 89
imp 103 265
imp 260 266
= 123 237
imp 268 89
all 269
imp 270 89
* 237 5
= 129 272
imp 273 89
all 274
imp 275 89
imp 103 276
imp 271 277
all 278
+ 237 1
= 280 107
imp 281 89
all 282
imp 283 89
* 237 17
+ 285 1
= 286 130
imp 287 89
all 288
imp 289 89
imp 103 290
imp 284 291
all 292
all 293
spec 139 5 200
spec 294 17 295
spec 279 1 296
spec 267 1 297
mp 192 298 200
spec 92 1 200
mp 92 299 300
mp 214 256 301
mp 208 209 302
intro 303
mp 193 202 304
intro 305
gen 306
gen 307
gen 308
intro 309
= 1 5
imp 311 89
spec 180 1 200
spec 179 5 313
= 8 107
imp 315 89
all 316
imp 317 89
imp 194 318
spec 171 5 200
spec 319 1 320
mp 165 321 200
mp 169 314 322
= 17 1
imp 324 116
spec 105 5 200
spec 325 1 326
refl 1
law 328
subst 311 1 5 200 329
mp 99 327 330
mp 103 200 331
intro 332
mp 312 323 333
intro 334
gen 335
gen 336
mp 188 310 337
intro 338
s 107
+ 340 1
= 341 17
imp 342 89
all 343
imp 344 89
spec 163 1 200
mp 157 346 200
s 122
+ 348 1
= 349 107
imp 350 89
all 351
imp 352 89
spec 351 1 200
+ 348 5
= 355 1
+ 107 5
= 1 107
+ 122 17
= 1 359
refl 357
law 361
subst 360 357 17 200 362
refl 17
law 364
subst 358 17 357 363 365
= 355 123
= 1 17
refl 5
law 369
subst 368 5 158 200 370
+ 1 107
+ 51 372
+ 107 158
+ 122 6
= 1 375
= 375 1
+ 51 1
+ 107 378
+ 51 5
+ 122 380
= 381 1
+ 51 108
+ 122 5
+ 51 384
= 385 378
+ 1 122
= 123 387
spec 15 107 200
spec 388 1 389
refl 383
law 391
subst 386 108 372 390 392
+ 122 378
+ 51 123
= 394 395
+ 237 8
+ 5 280
= 397 398
all 399
spec 34 107 200
spec 400 51 401
spec 396 1 402
subst 382 383 373 393 403
= 375 123
= 6 1
+ 1 51
spec 15 1 200
spec 14 51 408
+ 5 51
= 1 410
= 410 1
+ 1 0
s 413
+ 5 0
s 415
= 416 158
add0 1
law 418
refl 414
law 420
subst 417 413 1 419 421
addS 1 0
law 423
subst 412 414 158 422 424
refl 407
law 426
subst 411 407 158 425 427
subst 406 407 378 409 428
refl 374
law 430
subst 405 158 378 429 431
subst 377 379 373 404 432
subst 376 374 373 433 431
+ 51 107
+ 435 1
+ 51 122
+ 437 5
= 438 1
+ 437 1
= 440 395
+ 380 1
+ 51 8
= 442 443
all 444
spec 23 51 200
spec 445 107 446
spec 441 1 447
subst 439 383 373 393 448
= 355 13
= 348 1
+ 107 51
spec 388 51 389
+ 122 51
= 1 454
= 454 1
+ 107 0
s 457
+ 122 0
s 459
= 460 158
add0 107
law 462
refl 458
law 464
subst 461 457 107 463 465
addS 107 0
law 467
subst 456 458 340 466 468
refl 452
law 470
subst 455 452 340 469 471
subst 451 452 435 453 472
refl 341
law 474
subst 450 340 435 473 475
subst 356 436 373 449 476
subst 356 373 374 434 477
subst 367 158 5 371 478
subst 356 357 17 366 479
mp 342 354 480
intro 481
mp 353 200 482
intro 483
gen 484
mp 161 347 485
intro 486
dne 487
mp 345 200 488
intro 489
= 107 1
= 107 108
subst 311 1 0 200 329
= 1 457
+ 17 0
add0 17
law 496
refl 495
law 498
subst 494 495 17 497 499
subst 492 0 1 493 500
subst 491 25 5 200 501
mp 37 200 502
intro 503
dne 504
mp 345 200 505
intro 506
mp 157 490 507
intro 508
dne 509
mp 345 200 510
intro 511
gen 512
mp 102 200 513
intro 514
dne 515
intro 516
intro 517
gen 518
gen 519
mp 181 339 520
intro 521
imp 177 89
= 8 141
imp 524 89
all 525
imp 526 89
imp 523 527
all 528
imp 171 529
all 530
imp 97 89
= 8 0
imp 533 89
all 534
imp 535 89
imp 532 536
all 537
ind 171
spec 97 1 200
mp 97 200 540
intro 541
dne 542
intro 543
gen 544
mp 538 539 545
= 25 340
imp 547 89
all 548
imp 549 89
= 8 348
imp 551 89
all 552
imp 553 89
spec 148 1 200
spec 147 17 555
= 123 5
imp 557 89
all 558
imp 559 89
imp 560 89
= 8 122
imp 562 89
all 563
imp 564 89
imp 561 565
spec 566 1 200
= 349 5
imp 568 89
all 569
imp 570 89
= 349 6
imp 572 89
all 573
imp 574 89
imp 560 575
spec 148 17 200
spec 576 1 577
mp 116 578 200
subst 571 158 5 371 579
mp 345 200 580
intro 581
mp 194 567 582
mp 318 556 583
subst 554 158 5 371 584
mp 550 200 585
intro 586
gen 587
mp 161 347 588
intro 589
dne 590
mp 527 200 591
intro 592
= 8 340
imp 594 89
all 595
imp 596 89
spec 97 6 200
subst 597 0 1 493 598
mp 527 200 599
intro 600
mp 157 593 601
intro 602
dne 603
intro 604
gen 605
intro 606
gen 607
mp 531 546 608
mp 172 522 609
intro 610
= 158 0
imp 612 89
= 6 158
imp 614 89
all 615
imp 616 89
imp 613 617
imp 163 618
all 619
= 0 0
imp 621 89
= 0 158
imp 623 89
all 624
imp 625 89
imp 622 626
ind 163
refl 0
law 629
mp 621 200 630
intro 631
dne 632
intro 633
mp 627 628 634
= 158 158
spec 615 1 200
refl 158
law 638
mp 636 637 639
intro 640
intro 641
intro 642
gen 643
mp 620 635 644
mp 164 611 645
intro 646
nz 1
law 648
+ 5 158
= 650 415
+ 1 6
= 652 413
= 6 0
imp 653 654
+ 1 141
= 656 13
= 141 5
imp 657 658
all 659
spec 46 158 200
spec 660 0 661
spec 655 5 662
+ 17 6
= 664 1
+ 141 5
= 666 1
= 1 495
add0 5
law 669
refl 415
law 671
subst 668 415 5 670 672
subst 667 5 415 673 200
+ 51 13
= 1 666
+ 51 17
+ 677 5
= 678 1
+ 51 18
= 680 378
= 25 42
spec 15 5 200
spec 682 1 683
refl 443
law 685
subst 681 8 13 684 686
+ 677 1
+ 51 25
= 688 689
spec 445 5 446
spec 690 1 691
subst 679 443 675 687 692
= 666 13
= 141 1
spec 682 51 683
+ 17 51
= 1 697
= 697 1
s 495
= 700 158
refl 416
law 702
subst 701 415 5 670 703
addS 5 0
law 705
subst 699 416 6 704 706
refl 410
law 708
subst 698 410 6 707 709
subst 695 410 380 696 710
refl 7
law 712
subst 694 6 380 711 713
subst 667 442 675 693 714
subst 676 7 675 715 713
+ 5 378
+ 17 380
= 718 1
+ 17 378
= 720 689
+ 107 8
+ 5 108
= 722 723
all 724
spec 34 5 200
spec 725 51 726
spec 721 1 727
subst 719 443 675 687 728
= 664 25
refl 650
law 731
subst 730 158 378 429 732
subst 665 717 675 729 733
subst 665 675 7 716 734
subst 665 7 415 674 735
mp 651 663 736
mp 612 649 737
mp 89 200 738
intro 739
gen 740
mp 152 200 741
intro 742
dne 743
intro 744
gen 745
mp 155 647 746
intro 747
= 341 141
imp 749 89
all 750
imp 751 89
spec 750 1 200
+ 340 5
= 754 158
= 1 357
refl 25
law 757
subst 756 25 5 200 758
subst 368 5 25 759 370
= 754 1
+ 51 42
s 25
s 357
= 1 764
= 764 1
+ 42 51
+ 5 107
+ 768 51
= 769 1
+ 1 677
= 717 443
spec 34 1 200
spec 33 51 773
spec 772 17 774
+ 1 697
+ 5 452
= 777 8
= 108 372
spec 15 17 200
spec 779 51 780
refl 776
law 782
subst 778 697 677 781 783
+ 768 1
= 785 723
spec 23 1 200
spec 22 17 787
spec 786 51 788
subst 770 776 771 784 789
subst 770 771 762 775 790
s 42
= 1 769
+ 42 0
s 794
+ 768 0
s 796
= 797 158
add0 42
law 799
refl 795
law 801
subst 798 794 42 800 802
addS 42 0
law 804
subst 770 795 792 803 805
refl 767
law 807
subst 793 767 792 806 808
= 764 158
spec 779 1 780
refl 763
law 812
subst 810 25 42 811 813
subst 766 792 767 809 814
subst 766 767 762 791 815
subst 765 763 762 816 813
+ 435 5
= 818 1
+ 51 357
= 820 378
refl 689
law 822
subst 821 25 42 811 823
= 436 383
spec 445 17 446
spec 825 1 826
subst 819 689 762 824 827
= 754 13
= 340 1
= 1 452
= 452 1
= 458 158
refl 700
law 834
subst 833 495 17 497 835
addS 17 0
law 837
subst 832 700 141 836 838
refl 697
law 840
subst 831 697 141 839 841
subst 830 697 677 781 842
refl 142
law 844
subst 829 141 677 843 845
subst 761 688 762 828 846
subst 761 762 763 817 847
subst 755 25 5 760 848
mp 143 753 849
intro 850
mp 752 200 851
intro 852
gen 853
mp 102 200 854
intro 855
dne 856
intro 857
gen 858
gen 859
mp 149 748 860
intro 861
+ 238 1
= 863 128
imp 864 89
all 865
imp 866 89
v n6
* 868 122
+ 869 1
= 870 238
imp 871 89
all 872
imp 873 89
* 5 107
* 122 1
+ 875 876
+ 238 877
= 878 128
spec 872 877 200
* 17 122
+ 881 64
+ 869 882
* 1 107
= 883 884
+ 237 5
= 1 237
+ 868 17
= 1 888
refl 886
law 890
subst 889 886 122 200 891
refl 122
law 893
subst 887 122 886 892 894
* 888 5
+ 881 896
+ 869 897
* 888 1
= 898 899
= 1 384
refl 108
law 902
subst 901 108 17 200 903
subst 358 17 108 904 365
= 898 1
* 1 237
* 107 237
+ 875 908
+ 907 909
+ 64 910
* 886 108
* 888 384
= 1 913
= 913 1
+ 5 237
* 916 372
+ 17 868
+ 5 122
* 918 919
= 920 1
+ 64 875
+ 907 908
+ 922 923
* 5 17
+ 925 881
* 5 868
* 122 868
+ 927 928
+ 926 929
= 930 1
+ 875 923
+ 64 932
+ 881 929
+ 925 934
+ 925 1
= 935 936
+ 927 1
+ 881 938
+ 881 1
+ 927 940
= 939 941
+ 908 8
+ 908 1
+ 5 944
= 943 945
all 946
spec 34 875 200
spec 947 907 948
spec 942 908 949
refl 933
law 951
subst 937 932 910 950 952
+ 926 1
+ 925 940
= 954 955
* 17 107
+ 957 5
+ 958 1
+ 957 8
= 959 960
all 961
spec 23 64 200
spec 962 875 963
spec 956 923 964
subst 931 933 911 953 965
* 5 372
* 237 372
+ 967 968
* 17 919
* 868 919
+ 970 971
= 972 1
+ 922 968
+ 926 971
= 975 954
= 971 1
* 237 1
+ 978 238
* 868 5
+ 980 869
= 981 1
+ 907 238
+ 927 869
= 984 938
* 868 1
* 1 868
= 986 987
spec 66 237 200
spec 988 107 989
refl 983
law 991
subst 985 238 908 990 992
+ 1 869
= 981 994
spec 988 1 989
refl 979
law 997
subst 995 978 907 996 998
subst 982 983 923 993 999
* 868 8
+ 980 986
= 1001 1002
v n7
* 1004 8
* 1004 5
* 1004 1
+ 1006 1007
= 1005 1008
all 1009
spec 74 237 200
spec 1010 1 1011
spec 1003 107 1012
subst 977 979 923 1000 1013
refl 974
law 1015
subst 976 968 923 1014 1016
+ 1 971
= 972 1018
= 970 1
+ 59 875
+ 69 881
+ 1 881
= 1022 1023
* 1 17
= 70 1025
spec 66 5 200
spec 1026 1 1027
refl 1021
law 1029
subst 1024 59 64 1028 1030
* 107 8
* 107 1
+ 130 1033
= 1032 1034
all 1035
spec 74 5 200
spec 1036 1 1037
spec 72 107 1038
subst 1020 1021 922 1031 1039
refl 969
law 1041
subst 1019 967 922 1040 1042
subst 973 974 924 1017 1043
* 918 1
+ 70 986
= 1045 1046
* 357 1
+ 1033 59
= 1048 1049
all 1050
spec 80 5 200
spec 1051 237 1052
spec 1047 372 1053
subst 921 969 924 1044 1054
subst 921 924 911 966 1055
* 916 108
* 918 384
= 1058 1045
refl 1057
law 1060
subst 1059 108 372 390 1061
* 1 384
= 913 1063
+ 868 1
+ 1 868
= 1065 1066
spec 15 237 200
spec 1067 5 1068
refl 912
law 1070
subst 1064 886 916 1069 1071
subst 915 1057 917 1062 1072
subst 915 917 911 1056 1073
subst 914 912 911 1074 1071
+ 907 875
+ 64 1076
+ 908 1077
+ 927 881
+ 925 1079
+ 928 1080
= 1081 1
+ 908 1076
+ 64 1083
+ 928 1079
+ 925 1085
= 1086 936
= 1085 1
+ 908 875
+ 907 1089
+ 928 881
+ 927 1091
= 1092 938
+ 928 1
+ 1 928
= 1094 1095
spec 15 908 200
spec 1096 875 1097
refl 1090
law 1099
subst 1093 1089 909 1098 1100
+ 928 938
+ 927 1094
= 1102 1103
* 237 1004
+ 1105 8
+ 1105 1
+ 5 1107
= 1106 1108
all 1109
spec 34 908 200
spec 1110 907 1111
spec 1104 875 1112
subst 1088 1090 910 1101 1113
refl 1084
law 1115
subst 1087 1083 910 1114 1116
+ 928 936
+ 925 1094
= 1118 1119
spec 1110 64 1111
spec 1120 1076 1121
subst 1082 1084 911 1117 1122
* 886 1
+ 875 1124
+ 908 1125
+ 928 897
= 1127 1094
= 897 1
+ 64 907
+ 875 1130
+ 925 927
+ 881 1132
= 1133 1
+ 875 907
+ 64 1135
+ 881 927
+ 925 1137
= 1138 936
= 940 1023
spec 15 875 200
spec 1140 907 1141
refl 1136
law 1143
subst 1139 1135 1076 1142 1144
+ 881 936
= 1146 955
spec 947 64 948
spec 1147 907 1148
subst 1134 1136 1077 1145 1149
= 897 940
= 896 1
* 916 1
* 918 5
= 1154 1
+ 59 978
+ 69 980
= 1157 1
+ 64 978
+ 925 980
= 1160 936
refl 1159
law 1162
subst 1161 978 907 996 1163
+ 1 980
= 1157 1165
refl 1156
law 1167
subst 1166 59 64 1028 1168
subst 1158 1159 1130 1164 1169
spec 1047 1 1053
subst 1155 1156 1130 1170 1171
= 896 64
refl 1124
law 1174
subst 1173 886 916 1069 1175
subst 1152 1153 1130 1172 1176
refl 1125
law 1178
subst 1151 1124 1130 1177 1179
subst 1129 1131 1077 1150 1180
refl 1126
law 1182
subst 1128 1125 1077 1181 1183
+ 1 897
= 898 1185
+ 238 1125
refl 1187
law 1188
subst 1186 238 908 990 1189
subst 906 1126 1078 1184 1190
subst 906 1078 911 1123 1191
subst 906 911 912 1075 1192
subst 900 108 17 905 1193
subst 885 886 122 895 1194
mp 879 880 1195
intro 1196
mp 874 200 1197
intro 1198
gen 1199
mp 111 200 1200
intro 1201
dne 1202
mp 867 200 1203
intro 1204
gen 1205
mp 126 200 1206
intro 1207
dne 1208
intro 1209
intro 1210
gen 1211
gen 1212
gen 1213
gen 1214
mp 140 862 1215
intro 1216
= 123 17
imp 1218 89
all 1219
imp 1220 89
+ 122 8
= 1222 17
spec 282 8 200
+ 237 18
= 1225 1
= 1225 13
= 1 122
+ 237 17
= 1 1229
refl 384
law 1231
subst 1230 384 107 200 1232
refl 107
law 1234
subst 1228 107 384 1233 1235
+ 1 919
+ 384 1
+ 1229 5
= 1 1239
= 1239 1
+ 919 1
+ 17 237
+ 1243 5
= 1244 1
+ 5 387
spec 725 1 726
spec 32 122 1247
+ 5 123
+ 17 886
= 1250 25
+ 1 237
= 280 1252
spec 15 122 200
spec 1253 1 1254
refl 1249
law 1256
subst 1251 123 387 1255 1257
+ 1243 1
+ 17 280
= 1259 1260
+ 357 1
= 1262 722
all 1263
spec 23 5 200
spec 1264 122 1265
spec 1261 1 1266
subst 1245 1249 1246 1258 1267
subst 1245 1246 1237 1248 1268
= 1239 13
spec 1253 5 1254
refl 1238
law 1272
subst 1270 384 919 1271 1273
subst 1241 1242 1237 1269 1274
subst 1240 1238 1237 1275 1273
+ 122 13
+ 5 17
+ 237 1278
= 1279 1
+ 1 384
+ 5 1229
= 1282 8
refl 1281
law 1284
subst 1283 384 919 1271 1285
+ 868 8
+ 5 1065
= 1287 1288
all 1289
spec 34 122 200
spec 1290 1 1291
spec 399 5 1292
subst 1280 1281 1237 1286 1293
= 1225 280
refl 1222
law 1296
subst 1295 8 13 684 1297
subst 1226 1277 1237 1294 1298
subst 1226 1237 1238 1276 1299
subst 1227 384 107 1236 1300
subst 1226 108 17 905 1301
mp 1223 1224 1302
intro 1303
mp 284 200 1304
intro 1305
gen 1306
mp 111 200 1307
intro 1308
dne 1309
mp 1221 200 1310
intro 1311
gen 1312
mp 111 200 1313
intro 1314
dne 1315
intro 1316
intro 1317
gen 1318
gen 1319
gen 1320
mp 121 1217 1321
intro 1322
= 415 1
spec 101 0 200
= 495 1
subst 1326 5 1 200 670
mp 1324 1325 1327
intro 1328
intro 1329
gen 1330
gen 1331
mp 106 1323 1332
intro 1333
spec 95 1 200
spec 3 1 200
mp 3 1335 1336
intro 1337
gen 1338
mp 98 1334 1339
intro 1340
= 413 1
spec 90 0 200
mp 1342 1343 419
intro 1344
gen 1345
mp 93 1341 1346
intro 1347
* 69 158
* 5 158
* 17 1350
= 1349 1351
imp 84 1352
all 1353
* 59 0
* 1 0
* 5 1356
= 1355 1357
ind 84
* 69 0
= 1360 1
= 0 1
* 5 0
* 17 0
= 1364 70
= 1 1363
mul0 1
law 1367
refl 1356
law 1369
subst 1366 1356 0 1368 1370
refl 1363
law 1372
subst 1365 0 1356 1371 1373
= 1 1364
mul0 5
law 1376
subst 1375 1363 0 1377 1373
subst 1362 1363 1357 1374 1378
mul0 59
law 1380
subst 1361 0 1357 1379 1381
mp 1358 1359 1382
* 221 6
= 1384 1
+ 82 69
* 221 5
+ 1387 221
= 1388 1
+ 83 69
* 107 69
+ 1391 221
= 1392 1
+ 59 5
* 17 1394
+ 69 17
* 107 1396
= 1397 1033
* 17 6
= 1 1399
mulS 5 1
law 1401
refl 1350
law 1403
subst 1400 1350 1394 1402 1404
refl 1395
law 1406
subst 1398 1394 1350 1405 1407
= 1 1397
* 107 210
+ 1391 1033
= 1410 1411
* 122 8
+ 261 876
= 1413 1414
all 1415
spec 74 17 200
spec 1416 59 1417
spec 1412 5 1418
subst 1409 1395 1390 1419 1407
subst 1393 1395 1351 1408 1420
+ 1 221
= 1388 1422
refl 1386
law 1424
subst 1423 82 83 200 1425
subst 1389 1390 1351 1421 1426
mulS 69 1
law 1428
subst 1385 1386 1351 1427 1429
intro 1430
gen 1431
mp 1354 1383 1432
gen 1433
gen 1434
mp 87 1348 1435
intro 1436
+ 107 17
* 1438 5
= 1439 1
* 1 18
* 5 1438
= 1442 1
+ 1025 64
+ 875 925
= 1445 1
+ 70 64
+ 130 925
+ 130 1
= 1448 1449
spec 66 1 200
spec 65 5 1451
refl 1447
law 1453
subst 1450 64 59 1452 1454
+ 1 925
= 1445 1456
spec 65 17 1451
refl 1444
law 1459
subst 1457 1025 70 1458 1460
subst 1446 1447 77 1455 1461
* 5 108
+ 875 59
= 1463 1464
spec 74 1 200
spec 73 17 1466
spec 1465 5 1467
subst 1443 1444 77 1462 1468
* 1438 1
* 1 1438
= 1470 1471
spec 66 18 200
spec 1472 1 1473
subst 1440 1441 77 1469 1474
gen 1475
gen 1476
gen 1477
mp 81 1437 1478
intro 1479
* 17 650
* 17 158
+ 69 1482
= 1481 1483
imp 72 1484
all 1485
* 5 413
+ 59 1363
= 1487 1488
ind 72
* 17 415
= 1491 1
= 69 1
+ 59 0
+ 69 0
= 1495 210
refl 1494
law 1497
subst 1496 0 1363 1378 1498
= 1 1495
add0 59
law 1501
subst 1500 1494 59 1502 1498
subst 1493 1494 1488 1499 1503
= 1491 70
refl 1487
law 1506
subst 1505 413 1 419 1507
subst 1492 59 1488 1504 1508
mp 1489 1490 1509
* 107 664
= 1511 1
* 17 9
s 18
* 107 1514
= 1515 1
+ 68 17
* 107 18
+ 1518 107
= 1519 1
+ 71 17
+ 221 130
+ 1522 107
= 1523 1
+ 70 17
+ 69 1525
+ 130 107
+ 221 1527
= 1528 226
* 107 6
= 1 1530
mulS 17 1
law 1532
refl 1482
law 1534
subst 1531 1482 1525 1533 1535
refl 1526
law 1537
subst 1529 1525 1482 1536 1538
+ 1522 1
+ 221 1449
= 1540 1541
* 122 107
+ 1543 5
+ 1544 1
+ 1543 8
= 1545 1546
all 1547
spec 23 69 200
spec 1548 70 1549
spec 1542 17 1550
subst 1524 1526 1483 1539 1551
= 1519 372
refl 1517
law 1554
subst 1553 68 71 200 1555
subst 1520 1521 1483 1552 1556
mulS 17 8
law 1558
subst 1516 1517 1483 1557 1559
= 1511 1033
addS 5 1
law 1562
refl 1481
law 1564
subst 1561 650 9 1563 1565
subst 1512 1513 1483 1560 1566
intro 1567
gen 1568
mp 1486 1510 1569
gen 1570
gen 1571
mp 75 1480 1572
intro 1573
* 158 5
= 1350 1575
imp 65 1576
all 1577
= 1356 48
ind 65
= 1363 1
* 0 5
= 1 1582
spec 49 1 200
refl 48
law 1585
subst 1583 48 0 1584 1586
subst 1581 0 48 1587 1368
mp 1579 1580 1588
= 1399 1
= 1396 1
+ 64 5
* 6 17
= 1 1593
spec 62 1 200
spec 61 5 1595
refl 1575
law 1597
subst 1594 1575 1592 1596 1598
= 1396 42
refl 1394
law 1601
subst 1600 59 64 200 1602
subst 1591 1592 1575 1599 1603
subst 1590 1394 1575 1604 1402
intro 1605
gen 1606
mp 1578 1589 1607
gen 1608
mp 67 1574 1609
intro 1610
* 6 158
+ 1350 158
= 1612 1613
imp 61 1614
all 1615
* 158 0
+ 1356 0
= 1617 1618
ind 61
* 6 0
= 1621 1
+ 1363 0
= 1 1623
add0 1356
law 1625
refl 1618
law 1627
subst 1624 1618 1356 1626 1628
subst 1362 1356 1618 1629 1371
mul0 158
law 1631
subst 1622 0 1618 1630 1632
mp 1619 1620 1633
* 141 6
= 1635 1
+ 58 6
* 141 5
+ 1638 141
= 1639 1
+ 60 6
+ 69 5
+ 1642 141
= 1643 1
+ 60 5
s 1645
+ 1642 17
s 1647
= 1648 1
+ 1394 1
s 1650
+ 1396 5
s 1652
= 1653 1
+ 1394 158
+ 1396 6
= 1656 652
refl 1655
law 1658
subst 1657 1394 1350 1405 1659
= 1 1656
addS 1394 1
law 1662
subst 1661 1655 1651 1663 1659
subst 1654 1655 1613 1660 1664
= 1648 158
+ 1642 1
+ 210 5
= 1667 1668
+ 221 5
+ 1670 1
+ 226 5
= 1671 1672
all 1673
spec 29 59 200
spec 1674 1 1675
spec 1669 5 1676
refl 1646
law 1678
subst 1666 1645 1650 1677 1679
subst 1649 1651 1613 1665 1680
addS 60 5
law 1682
subst 1644 1646 1613 1681 1683
= 1639 656
refl 1637
law 1686
subst 1685 58 60 200 1687
subst 1640 1641 1613 1684 1688
mulS 6 1
law 1690
subst 1636 1637 1613 1689 1691
intro 1692
gen 1693
mp 1616 1634 1694
gen 1695
mp 63 1611 1696
intro 1697
* 51 158
= 1699 158
imp 56 1700
all 1701
* 51 0
= 1703 0
ind 56
mul0 51
law 1706
mp 1704 1705 1707
* 51 6
= 1709 1
+ 55 51
* 51 5
+ 1712 51
= 1713 1
+ 55 0
s 1715
+ 1712 0
s 1717
= 1718 1
s 55
s 1712
= 1721 158
refl 1720
law 1723
subst 1722 55 1 200 1724
= 1718 158
add0 55
law 1727
refl 1716
law 1729
subst 1726 1715 55 1728 1730
subst 1719 1720 158 1725 1731
addS 55 0
law 1733
subst 1714 1716 158 1732 1734
mulS 51 1
law 1736
subst 1710 1711 158 1735 1737
intro 1738
gen 1739
mp 1702 1708 1740
mp 57 1698 1741
intro 1742
* 5 51
= 1744 1
+ 1356 1
+ 1363 5
= 1747 1
= 1747 13
refl 1746
law 1750
subst 1749 1356 0 1368 1751
subst 1748 2 1 1336 1752
mulS 1 0
law 1754
subst 1745 1746 1 1753 1755
gen 1756
mp 54 1743 1757
intro 1758
* 0 158
= 1760 0
imp 49 1761
all 1762
* 0 0
= 1764 0
ind 49
mul0 0
law 1767
mp 1765 1766 1768
* 0 6
= 1770 1
+ 48 0
+ 1582 0
= 1773 1
add0 48
law 1775
subst 1774 48 0 200 1776
mulS 0 1
law 1778
subst 1771 1772 0 1777 1779
intro 1780
gen 1781
mp 1763 1769 1782
mp 50 1759 1783
intro 1784
= 108 25
= 107 17
imp 1786 1787
= 123 8
= 122 5
imp 1789 1790
all 1791
spec 40 17 200
spec 1792 5 1793
spec 1788 1 1794
= 357 1
= 768 1
spec 14 5 408
subst 1797 13 8 1798 200
subst 1796 42 8 1799 811
mp 36 1795 1800
intro 1801
gen 1802
gen 1803
gen 1804
mp 47 1785 1805
intro 1806
+ 17 158
= 1808 650
imp 1809 37
imp 38 1810
all 1811
= 415 413
imp 1813 99
ind 38
subst 1326 413 1 419 200
subst 324 415 1 1816 673
intro 1817
mp 1814 1815 1818
= 763 9
inj 25 8
law 1821
+ 107 6
= 1823 1
subst 1824 650 9 1563 200
= 1 1823
addS 17 1
law 1827
refl 1808
law 1829
subst 1826 1808 763 1828 1830
subst 766 1808 9 1825 1831
mp 1820 1822 1832
mp 36 200 1833
intro 1834
intro 1835
gen 1836
mp 1812 1819 1837
gen 1838
gen 1839
mp 41 1807 1840
intro 1841
+ 107 18
= 1843 1
+ 1438 5
= 1845 1
+ 1278 1
+ 17 107
+ 1848 1
+ 17 108
= 1849 1850
spec 1264 17 1265
spec 1851 1 1852
= 1845 13
spec 779 5 780
refl 19
law 1856
subst 1854 18 1278 1855 1857
subst 1846 1847 31 1853 1858
= 1 1845
+ 1438 1
+ 107 25
= 1861 1862
= 1238 1222
all 1864
spec 23 17 200
spec 1865 5 1866
spec 1863 1 1867
subst 1860 19 20 1868 1857
subst 1844 19 31 1859 1869
gen 1870
gen 1871
gen 1872
mp 35 1842 1873
intro 1874
+ 17 13
+ 357 17
= 1 1877
spec 1865 1 1866
spec 1263 5 1879
refl 26
law 1881
subst 1878 26 1876 1880 1882
= 1843 108
refl 20
law 1885
subst 1884 8 13 684 1886
subst 1844 1876 26 1883 1887
subst 1846 20 26 1888 1868
gen 1889
gen 1890
gen 1891
mp 30 1875 1892
intro 1893
+ 18 158
+ 17 650
= 1895 1896
imp 21 1897
all 1898
+ 8 0
+ 5 413
= 1900 1901
ind 21
+ 18 0
= 1904 1
= 18 25
= 1 415
refl 413
law 1908
subst 1907 413 1 419 1909
refl 8
law 1911
subst 1906 1 413 1910 1912
add0 8
law 1914
subst 1905 8 1901 1913 1915
mp 1902 1903 1916
+ 1438 6
= 1918 1
s 19
s 1845
= 1921 1
s 20
s 1843
= 1924 1
+ 17 9
+ 107 1514
= 1927 108
= 1 664
subst 1929 650 9 1563 732
refl 1926
law 1931
subst 1928 9 650 1930 1932
= 1 1927
addS 17 8
law 1935
subst 1934 1926 1923 1936 1932
subst 1925 1926 1896 1933 1937
= 1921 158
refl 1920
law 1940
subst 1939 19 20 200 1941
subst 1922 1923 1896 1938 1942
addS 18 1
law 1944
subst 1919 1920 1896 1943 1945
intro 1946
gen 1947
mp 1899 1917 1948
gen 1949
gen 1950
mp 24 1894 1951
intro 1952
+ 158 5
= 650 1954
imp 14 1955
all 1956
= 413 2
ind 14
+ 0 5
= 1 1960
refl 2
law 1962
subst 1961 2 1 1336 1963
subst 1324 1 2 1964 419
mp 1958 1959 1965
= 1514 1
s 13
+ 6 17
= 1 1969
spec 11 1 200
spec 10 5 1971
refl 1954
law 1973
subst 1970 1954 1968 1972 1974
= 1514 158
refl 9
law 1977
subst 1976 8 13 200 1978
subst 1967 1968 1954 1975 1979
subst 665 9 1954 1980 1563
intro 1981
gen 1982
mp 1957 1966 1983
gen 1984
mp 16 1953 1985
intro 1986
+ 6 158
s 650
= 1988 1989
imp 10 1990
all 1991
+ 158 0
= 1993 414
ind 10
+ 6 0
= 1996 1
subst 614 1 413 1910 639
add0 158
law 1999
subst 1997 158 414 1998 2000
mp 1994 1995 2001
+ 141 6
= 2003 1
s 7
s 666
= 2006 1
s 9
s 1514
= 2009 158
refl 2008
law 2011
subst 2010 9 650 1930 2012
= 2006 158
refl 2005
law 2015
subst 2014 7 9 200 2016
subst 2007 2008 1989 2013 2017
addS 6 1
law 2019
subst 2004 2005 1989 2018 2020
intro 2021
gen 2022
mp 1992 2002 2023
gen 2024
mp 12 1987 2025
intro 2026
+ 0 158
= 2028 158
imp 3 2029
all 2030
+ 0 0
= 2032 0
ind 3
add0 0
law 2035
mp 2033 2034 2036
+ 0 6
= 2038 1
s 2
s 1960
= 2041 158
refl 2040
law 2043
subst 2042 2 1 200 2044
addS 0 1
law 2046
subst 2039 2040 158 2045 2047
intro 2048
gen 2049
mp 2031 2037 2050
mp 4 2027 2051"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (n0 * n2)) + n3) = (n1 * n2)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (n0 * n2)) + n3) = (n1 * n2))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)))))) :=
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
