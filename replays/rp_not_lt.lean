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
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
imp 9 6
+ 4 2
= 11 0
imp 12 6
all 13
imp 14 6
imp 10 15
all 16
all 17"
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
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 5 1
= 25 5
imp 83 77
all 84
imp 85 77
imp 82 86
all 87
all 88
s 17
+ 90 1
= 91 6
imp 92 77
all 93
imp 94 77
imp 86 95
all 96
all 97
= 1 0
imp 99 77
s 1
= 5 101
imp 102 77
all 103
imp 104 77
imp 100 105
all 106
imp 86 77
= 8 17
imp 109 77
all 110
imp 111 77
imp 108 112
all 113
all 114
imp 82 77
= 91 5
imp 117 77
all 118
imp 119 77
imp 116 120
imp 86 121
all 122
all 123
= 7 17
imp 125 77
all 126
imp 127 77
imp 108 128
all 129
all 130
hyp
imp 112 77
spec 130 1 132
spec 129 5 134
mp 133 135 132
mp 120 132 136
intro 137
dne 138
intro 139
gen 140
gen 141
intro 142
= 1 5
imp 144 77
spec 123 1 132
spec 122 5 146
v n3
+ 148 1
= 149 5
imp 150 77
all 151
imp 152 77
imp 153 77
= 8 148
imp 155 77
all 156
imp 157 77
imp 154 158
spec 114 5 132
spec 159 1 160
mp 108 161 132
mp 112 147 162
= 17 1
imp 164 153
spec 88 5 132
spec 165 1 166
refl 1
law 168
subst 144 1 5 132 169
mp 82 167 170
mp 86 132 171
intro 172
mp 145 163 173
intro 174
gen 175
gen 176
mp 131 143 177
intro 178
s 148
+ 180 1
= 181 17
imp 182 77
all 183
imp 184 77
spec 106 1 132
mp 100 186 132
v n4
s 188
+ 189 1
= 190 148
imp 191 77
all 192
imp 193 77
spec 192 1 132
+ 189 5
= 196 1
+ 148 5
= 1 148
+ 188 17
= 1 200
refl 198
law 202
subst 201 198 17 132 203
refl 17
law 205
subst 199 17 198 204 206
+ 188 1
= 196 208
= 1 17
refl 5
law 211
subst 210 5 101 132 212
+ 1 148
+ 39 214
+ 148 101
+ 188 6
= 1 217
= 217 1
+ 39 1
+ 148 220
+ 39 5
+ 188 222
= 223 1
+ 39 149
+ 188 5
+ 39 226
= 227 220
+ 1 188
= 208 229
spec 15 148 132
spec 230 1 231
refl 225
law 233
subst 228 149 214 232 234
+ 188 220
+ 39 208
= 236 237
v n5
+ 239 8
+ 239 1
+ 5 241
= 240 242
all 243
spec 34 148 132
spec 244 39 245
spec 238 1 246
subst 224 225 215 235 247
= 217 208
= 6 1
+ 1 39
spec 15 1 132
spec 14 39 252
+ 5 39
= 1 254
= 254 1
+ 1 0
s 257
+ 5 0
s 259
= 260 101
add0 1
law 262
refl 258
law 264
subst 261 257 1 263 265
addS 1 0
law 267
subst 256 258 101 266 268
refl 251
law 270
subst 255 251 101 269 271
subst 250 251 220 253 272
refl 216
law 274
subst 249 101 220 273 275
subst 219 221 215 248 276
subst 218 216 215 277 275
+ 39 148
+ 279 1
+ 39 188
+ 281 5
= 282 1
+ 281 1
= 284 237
+ 222 1
+ 39 8
= 286 287
all 288
spec 23 39 132
spec 289 148 290
spec 285 1 291
subst 283 225 215 235 292
= 196 13
= 189 1
+ 148 39
spec 230 39 231
+ 188 39
= 1 298
= 298 1
+ 148 0
s 301
+ 188 0
s 303
= 304 101
add0 148
law 306
refl 302
law 308
subst 305 301 148 307 309
addS 148 0
law 311
subst 300 302 180 310 312
refl 296
law 314
subst 299 296 180 313 315
subst 295 296 279 297 316
refl 181
law 318
subst 294 180 279 317 319
subst 197 280 215 293 320
subst 197 215 216 278 321
subst 209 101 5 213 322
subst 197 198 17 207 323
mp 182 195 324
intro 325
mp 194 132 326
intro 327
gen 328
mp 104 187 329
intro 330
dne 331
mp 185 132 332
intro 333
= 17 5
= 148 1
= 148 149
subst 144 1 0 132 169
= 1 301
+ 17 0
add0 17
law 341
refl 340
law 343
subst 339 340 17 342 344
subst 337 0 1 338 345
subst 336 25 5 132 346
mp 335 132 347
intro 348
dne 349
mp 185 132 350
intro 351
mp 100 334 352
intro 353
dne 354
mp 185 132 355
intro 356
gen 357
mp 85 132 358
intro 359
dne 360
intro 361
intro 362
gen 363
gen 364
mp 124 179 365
intro 366
imp 120 77
= 8 90
imp 369 77
all 370
imp 371 77
imp 368 372
all 373
imp 114 374
all 375
imp 80 77
= 8 0
imp 378 77
all 379
imp 380 77
imp 377 381
all 382
ind 114
spec 80 1 132
mp 80 132 385
intro 386
dne 387
intro 388
gen 389
mp 383 384 390
= 25 180
imp 392 77
all 393
imp 394 77
= 8 189
imp 396 77
all 397
imp 398 77
spec 97 1 132
spec 96 17 400
= 208 5
imp 402 77
all 403
imp 404 77
imp 405 77
= 8 188
imp 407 77
all 408
imp 409 77
imp 406 410
spec 411 1 132
= 190 5
imp 413 77
all 414
imp 415 77
= 190 6
imp 417 77
all 418
imp 419 77
imp 405 420
spec 97 17 132
spec 421 1 422
mp 153 423 132
subst 416 101 5 213 424
mp 185 132 425
intro 426
mp 154 412 427
mp 158 401 428
subst 399 101 5 213 429
mp 395 132 430
intro 431
gen 432
mp 104 187 433
intro 434
dne 435
mp 372 132 436
intro 437
= 8 180
imp 439 77
all 440
imp 441 77
spec 80 6 132
subst 442 0 1 338 443
mp 372 132 444
intro 445
mp 100 438 446
intro 447
dne 448
intro 449
gen 450
intro 451
gen 452
mp 376 391 453
mp 115 367 454
intro 455
= 101 0
imp 457 77
= 6 101
imp 459 77
all 460
imp 461 77
imp 458 462
imp 106 463
all 464
= 0 0
imp 466 77
= 0 101
imp 468 77
all 469
imp 470 77
imp 467 471
ind 106
refl 0
law 474
mp 466 132 475
intro 476
dne 477
intro 478
mp 472 473 479
= 101 101
spec 460 1 132
refl 101
law 483
mp 481 482 484
intro 485
intro 486
intro 487
gen 488
mp 465 480 489
mp 107 456 490
intro 491
= 181 90
imp 493 77
all 494
imp 495 77
spec 494 1 132
+ 180 5
= 498 101
= 1 198
refl 25
law 501
subst 500 25 5 132 502
subst 210 5 25 503 212
= 498 1
+ 1 17
+ 39 506
s 25
s 198
= 1 509
= 509 1
+ 506 39
+ 5 148
+ 513 39
= 514 1
+ 39 17
+ 1 516
+ 5 220
= 518 287
spec 34 1 132
spec 33 39 520
spec 519 17 521
+ 17 39
+ 1 523
+ 5 296
= 525 8
= 149 214
spec 15 17 132
spec 527 39 528
refl 524
law 530
subst 526 523 516 529 531
+ 513 1
+ 5 149
= 533 534
spec 23 1 132
spec 22 17 536
spec 535 39 537
subst 515 524 517 532 538
subst 515 517 507 522 539
s 506
= 1 514
+ 506 0
s 543
+ 513 0
s 545
= 546 101
add0 506
law 548
refl 544
law 550
subst 547 543 506 549 551
addS 506 0
law 553
subst 515 544 541 552 554
refl 512
law 556
subst 542 512 541 555 557
= 509 101
spec 527 1 528
refl 508
law 561
subst 559 25 506 560 562
subst 511 541 512 558 563
subst 511 512 507 540 564
subst 510 508 507 565 562
+ 516 1
+ 279 5
= 568 1
+ 39 25
+ 39 198
= 571 220
refl 570
law 573
subst 572 25 506 560 574
= 280 225
spec 289 17 290
spec 576 1 577
subst 569 570 507 575 578
= 498 13
= 180 1
= 1 296
= 296 1
s 340
= 302 101
refl 584
law 586
subst 585 340 17 342 587
addS 17 0
law 589
subst 583 584 90 588 590
refl 523
law 592
subst 582 523 90 591 593
subst 581 523 516 529 594
refl 91
law 596
subst 580 90 516 595 597
subst 505 567 507 579 598
subst 505 507 508 566 599
subst 499 25 5 504 600
mp 92 497 601
intro 602
mp 496 132 603
intro 604
gen 605
mp 85 132 606
intro 607
dne 608
intro 609
gen 610
gen 611
mp 98 492 612
intro 613
= 259 1
spec 84 0 132
= 340 1
add0 5
law 618
subst 617 5 1 132 619
mp 615 616 620
intro 621
intro 622
gen 623
gen 624
mp 89 614 625
intro 626
spec 78 1 132
spec 3 1 132
mp 3 628 629
intro 630
gen 631
mp 81 627 632
intro 633
* 57 101
* 5 101
* 17 636
= 635 637
imp 72 638
all 639
* 47 0
* 1 0
* 5 642
= 641 643
ind 72
* 57 0
= 646 1
= 0 1
* 5 0
* 17 0
= 650 58
= 1 649
mul0 1
law 653
refl 642
law 655
subst 652 642 0 654 656
refl 649
law 658
subst 651 0 642 657 659
= 1 650
mul0 5
law 662
subst 661 649 0 663 659
subst 648 649 643 660 664
mul0 47
law 666
subst 647 0 643 665 667
mp 644 645 668
* 148 17
* 670 6
= 671 1
+ 70 57
* 670 5
+ 674 670
= 675 1
+ 71 57
* 148 57
+ 678 670
= 679 1
+ 47 5
* 17 681
+ 57 17
* 148 683
* 148 1
= 684 685
* 17 6
= 1 687
mulS 5 1
law 689
refl 636
law 691
subst 688 636 681 690 692
refl 682
law 694
subst 686 681 636 693 695
= 1 684
+ 57 1
* 148 698
+ 678 685
= 699 700
* 188 8
* 188 5
* 188 1
+ 703 704
= 702 705
all 706
spec 62 17 132
spec 707 47 708
spec 701 5 709
subst 697 682 677 710 695
subst 680 682 637 696 711
+ 1 670
= 675 713
refl 673
law 715
subst 714 70 71 132 716
subst 676 677 637 712 717
mulS 57 1
law 719
subst 672 673 637 718 720
intro 721
gen 722
mp 640 669 723
gen 724
gen 725
mp 75 634 726
intro 727
+ 148 17
* 729 5
= 730 1
* 1 18
* 5 729
= 733 1
* 1 17
+ 735 52
* 5 148
* 5 17
+ 737 738
= 739 1
+ 58 52
* 148 5
+ 742 738
+ 742 1
= 743 744
spec 54 1 132
spec 53 5 746
refl 741
law 748
subst 745 52 47 747 749
+ 1 738
= 739 751
spec 53 17 746
refl 736
law 754
subst 752 735 58 753 755
subst 740 741 65 750 756
* 5 149
+ 737 47
= 758 759
spec 62 1 132
spec 61 17 761
spec 760 5 762
subst 734 736 65 757 763
* 729 1
* 1 729
= 765 766
spec 54 18 132
spec 767 1 768
subst 731 732 65 764 769
gen 770
gen 771
gen 772
mp 69 728 773
intro 774
+ 5 101
* 17 776
* 17 101
+ 57 778
= 777 779
imp 60 780
all 781
* 5 257
+ 47 649
= 783 784
ind 60
* 17 259
= 787 1
= 57 1
+ 47 0
+ 57 0
= 791 698
refl 790
law 793
subst 792 0 649 664 794
= 1 791
add0 47
law 797
subst 796 790 47 798 794
subst 789 790 784 795 799
= 787 58
refl 783
law 802
subst 801 257 1 263 803
subst 788 47 784 800 804
mp 785 786 805
+ 17 6
* 148 807
= 808 1
* 17 9
s 18
* 148 811
= 812 1
+ 56 17
* 148 18
+ 815 148
= 816 1
+ 59 17
+ 670 742
+ 819 148
= 820 1
+ 58 17
+ 57 822
+ 742 148
+ 670 824
+ 670 1
= 825 826
* 148 6
= 1 828
mulS 17 1
law 830
refl 778
law 832
subst 829 778 822 831 833
refl 823
law 835
subst 827 822 778 834 836
+ 819 1
+ 670 744
= 838 839
* 188 148
+ 841 5
+ 842 1
+ 841 8
= 843 844
all 845
spec 23 57 132
spec 846 58 847
spec 840 17 848
subst 821 823 779 837 849
= 816 214
refl 814
law 852
subst 851 56 59 132 853
subst 817 818 779 850 854
mulS 17 8
law 856
subst 813 814 779 855 857
= 808 685
addS 5 1
law 860
refl 777
law 862
subst 859 776 9 861 863
subst 809 810 779 858 864
intro 865
gen 866
mp 782 806 867
gen 868
gen 869
mp 63 775 870
intro 871
* 101 5
= 636 873
imp 53 874
all 875
= 642 36
ind 53
= 649 1
* 0 5
= 1 880
spec 37 1 132
refl 36
law 883
subst 881 36 0 882 884
subst 879 0 36 885 654
mp 877 878 886
= 687 1
= 683 1
+ 52 5
* 6 17
= 1 891
spec 50 1 132
spec 49 5 893
refl 873
law 895
subst 892 873 890 894 896
= 683 506
refl 681
law 899
subst 898 47 52 132 900
subst 889 890 873 897 901
subst 888 681 873 902 690
intro 903
gen 904
mp 876 887 905
gen 906
mp 55 872 907
intro 908
* 6 101
+ 636 101
= 910 911
imp 49 912
all 913
* 101 0
+ 642 0
= 915 916
ind 49
* 6 0
= 919 1
+ 649 0
= 1 921
add0 642
law 923
refl 916
law 925
subst 922 916 642 924 926
subst 648 642 916 927 657
mul0 101
law 929
subst 920 0 916 928 930
mp 917 918 931
* 90 6
= 933 1
+ 46 6
* 90 5
+ 936 90
= 937 1
+ 48 6
+ 57 5
+ 940 90
= 941 1
+ 48 5
s 943
+ 940 17
s 945
= 946 1
+ 681 1
s 948
+ 683 5
s 950
= 951 1
+ 681 101
+ 683 6
+ 1 6
= 954 955
refl 953
law 957
subst 956 681 636 693 958
= 1 954
addS 681 1
law 961
subst 960 953 949 962 958
subst 952 953 911 959 963
= 946 101
+ 940 1
+ 698 5
= 966 967
+ 670 5
+ 969 1
+ 826 5
= 970 971
all 972
spec 29 47 132
spec 973 1 974
spec 968 5 975
refl 944
law 977
subst 965 943 948 976 978
subst 947 949 911 964 979
addS 48 5
law 981
subst 942 944 911 980 982
+ 1 90
= 937 984
refl 935
law 986
subst 985 46 48 132 987
subst 938 939 911 983 988
mulS 6 1
law 990
subst 934 935 911 989 991
intro 992
gen 993
mp 914 932 994
gen 995
mp 51 909 996
intro 997
* 39 101
= 999 101
imp 44 1000
all 1001
* 39 0
= 1003 0
ind 44
mul0 39
law 1006
mp 1004 1005 1007
* 39 6
= 1009 1
+ 43 39
* 39 5
+ 1012 39
= 1013 1
+ 43 0
s 1015
+ 1012 0
s 1017
= 1018 1
s 43
s 1012
= 1021 101
refl 1020
law 1023
subst 1022 43 1 132 1024
= 1018 101
add0 43
law 1027
refl 1016
law 1029
subst 1026 1015 43 1028 1030
subst 1019 1020 101 1025 1031
addS 43 0
law 1033
subst 1014 1016 101 1032 1034
mulS 39 1
law 1036
subst 1010 1011 101 1035 1037
intro 1038
gen 1039
mp 1002 1008 1040
mp 45 998 1041
intro 1042
* 5 39
= 1044 1
+ 642 1
+ 649 5
= 1047 1
= 1047 13
refl 1046
law 1050
subst 1049 642 0 654 1051
subst 1048 2 1 629 1052
mulS 1 0
law 1054
subst 1045 1046 1 1053 1055
gen 1056
mp 42 1043 1057
intro 1058
* 0 101
= 1060 0
imp 37 1061
all 1062
* 0 0
= 1064 0
ind 37
mul0 0
law 1067
mp 1065 1066 1068
* 0 6
= 1070 1
+ 36 0
+ 880 0
= 1073 1
add0 36
law 1075
subst 1074 36 0 132 1076
mulS 0 1
law 1078
subst 1071 1072 0 1077 1079
intro 1080
gen 1081
mp 1063 1069 1082
mp 38 1059 1083
intro 1084
+ 148 18
= 1086 1
+ 729 5
= 1088 1
+ 5 17
+ 1090 1
+ 17 148
+ 1092 1
+ 17 149
= 1093 1094
+ 198 1
+ 148 8
= 1096 1097
all 1098
spec 23 5 132
spec 1099 17 1100
spec 1095 1 1101
= 1088 13
spec 527 5 528
refl 19
law 1105
subst 1103 18 1090 1104 1106
subst 1089 1091 31 1102 1107
= 1 1088
+ 729 1
+ 148 25
= 1110 1111
+ 226 1
+ 188 8
= 1113 1114
all 1115
spec 23 17 132
spec 1116 5 1117
spec 1112 1 1118
subst 1109 19 20 1119 1106
subst 1087 19 31 1108 1120
gen 1121
gen 1122
gen 1123
mp 35 1085 1124
intro 1125
+ 17 13
+ 198 17
= 1 1128
spec 1116 1 1117
spec 1098 5 1130
refl 26
law 1132
subst 1129 26 1127 1131 1133
= 1086 149
= 25 506
spec 15 5 132
spec 1136 1 1137
refl 20
law 1139
subst 1135 8 13 1138 1140
subst 1087 1127 26 1134 1141
subst 1089 20 26 1142 1119
gen 1143
gen 1144
gen 1145
mp 30 1126 1146
intro 1147
+ 18 101
+ 17 776
= 1149 1150
imp 21 1151
all 1152
+ 8 0
+ 5 257
= 1154 1155
ind 21
+ 18 0
= 1158 1
= 18 25
= 1 259
refl 257
law 1162
subst 1161 257 1 263 1163
refl 8
law 1165
subst 1160 1 257 1164 1166
add0 8
law 1168
subst 1159 8 1155 1167 1169
mp 1156 1157 1170
+ 729 6
= 1172 1
s 19
s 1088
= 1175 1
s 20
s 1086
= 1178 1
+ 17 9
+ 148 811
= 1181 149
= 1 807
refl 776
law 1184
subst 1183 776 9 861 1185
refl 1180
law 1187
subst 1182 9 776 1186 1188
= 1 1181
addS 17 8
law 1191
subst 1190 1180 1177 1192 1188
subst 1179 1180 1150 1189 1193
= 1175 101
refl 1174
law 1196
subst 1195 19 20 132 1197
subst 1176 1177 1150 1194 1198
addS 18 1
law 1200
subst 1173 1174 1150 1199 1201
intro 1202
gen 1203
mp 1153 1171 1204
gen 1205
gen 1206
mp 24 1148 1207
intro 1208
+ 101 5
= 776 1210
imp 14 1211
all 1212
= 257 2
ind 14
+ 0 5
= 1 1216
refl 2
law 1218
subst 1217 2 1 629 1219
subst 615 1 2 1220 263
mp 1214 1215 1221
= 807 1
= 811 1
s 13
+ 6 17
= 1 1226
spec 11 1 132
spec 10 5 1228
refl 1210
law 1230
subst 1227 1210 1225 1229 1231
= 811 101
refl 9
law 1234
subst 1233 8 13 132 1235
subst 1224 1225 1210 1232 1236
subst 1223 9 1210 1237 861
intro 1238
gen 1239
mp 1213 1222 1240
gen 1241
mp 16 1209 1242
intro 1243
+ 6 101
s 776
= 1245 1246
imp 10 1247
all 1248
+ 101 0
= 1250 258
ind 10
+ 6 0
= 1253 1
subst 459 1 257 1164 484
add0 101
law 1256
subst 1254 101 258 1255 1257
mp 1251 1252 1258
+ 90 6
= 1260 1
s 7
+ 90 5
s 1263
= 1264 1
s 9
s 811
= 1267 101
refl 1266
law 1269
subst 1268 9 776 1186 1270
= 1264 101
refl 1262
law 1273
subst 1272 7 9 132 1274
subst 1265 1266 1246 1271 1275
addS 6 1
law 1277
subst 1261 1262 1246 1276 1278
intro 1279
gen 1280
mp 1249 1259 1281
gen 1282
mp 12 1244 1283
intro 1284
+ 0 101
= 1286 101
imp 3 1287
all 1288
+ 0 0
= 1290 0
ind 3
add0 0
law 1293
mp 1291 1292 1294
+ 0 6
= 1296 1
s 2
s 1216
= 1299 101
refl 1298
law 1301
subst 1300 2 1 132 1302
addS 0 1
law 1304
subst 1297 1298 101 1303 1305
intro 1306
gen 1307
mp 1289 1295 1308
mp 4 1285 1309"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → False) → (∃ n2 : Nat, ((n1 + n2) = n0))))) :=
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
