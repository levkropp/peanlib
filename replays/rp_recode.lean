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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
+ 4 2
v n3
= 10 11
imp 12 6
all 13
imp 14 6
* 4 2
v n2
= 16 17
imp 18 6
all 19
imp 20 6
imp 15 21
imp 9 22
all 23
v n4
+ 25 2
= 26 4
imp 27 6
all 28
imp 29 6
s 17
+ 31 2
v n5
= 32 33
imp 34 6
all 35
imp 36 6
s 4
+ 38 2
v n6
* 31 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
v n7
* 2 42
+ 48 4
= 47 49
imp 50 6
all 51
imp 52 6
imp 53 6
imp 46 54
imp 55 6
* 31 25
s 57
= 39 58
imp 59 6
all 60
imp 61 6
* 2 58
+ 63 4
= 11 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
imp 56 71
imp 37 72
all 73
all 74
imp 75 6
all 76
imp 77 6
imp 30 78
imp 24 79
imp 9 80
all 81
all 82
all 83
all 84"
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
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 216 5
imp 276 89
all 277
imp 278 89
imp 279 197
all 280
* 5 5
* 5 282
s 283
= 58 284
imp 285 89
all 286
imp 287 89
imp 279 288
all 289
= 216 17
imp 291 89
all 292
imp 293 89
= 216 69
imp 295 89
all 296
imp 297 89
imp 279 298
imp 294 299
all 300
all 301
* 112 17
* 303 59
* 148 70
= 304 305
all 306
all 307
all 308
all 309
= 216 127
imp 311 89
all 312
imp 313 89
= 8 127
imp 315 89
all 316
imp 317 89
v n5
= 59 319
imp 320 89
all 321
imp 322 89
imp 318 323
imp 279 324
all 325
= 25 112
imp 327 89
all 328
imp 329 89
= 7 17
imp 331 89
all 332
imp 333 89
* 168 319
s 335
* 336 5
* 222 319
s 338
* 339 1
s 340
= 337 341
imp 342 89
all 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 334 348
imp 330 349
imp 326 350
imp 314 351
all 352
all 353
all 354
all 355
s 70
* 5 357
+ 358 1
* 17 359
s 360
s 69
* 362 357
= 361 363
all 364
all 365
all 366
* 112 1
= 368 17
imp 369 89
all 370
imp 371 89
= 368 69
imp 373 89
all 374
imp 375 89
imp 372 376
all 377
all 378
all 379
imp 173 108
all 381
all 382
= 59 112
imp 384 89
all 385
imp 386 89
imp 204 387
imp 279 388
all 389
= 7 112
imp 391 89
all 392
imp 393 89
* 6 127
s 395
* 396 1
* 222 127
s 398
* 399 17
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 394 405
all 406
imp 407 89
all 408
imp 409 89
imp 390 410
imp 294 411
all 412
all 413
s 227
+ 303 5
* 415 416
+ 17 417
* 1 416
+ 419 17
* 420 222
+ 421 5
= 418 422
all 423
all 424
all 425
all 426
= 169 399
imp 428 89
all 429
imp 430 89
* 1 399
+ 432 17
= 319 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
* 399 1
= 441 5
imp 442 89
all 443
imp 444 89
+ 319 5
= 446 433
imp 447 89
all 448
imp 449 89
imp 450 89
imp 431 451
imp 452 89
imp 445 453
imp 440 454
all 455
all 456
all 457
all 458
all 459
= 216 112
imp 461 89
all 462
imp 463 89
= 8 112
imp 465 89
all 466
imp 467 89
= 59 127
imp 469 89
all 470
imp 471 89
imp 468 472
imp 279 473
all 474
= 5 433
imp 476 89
all 477
imp 478 89
imp 479 89
imp 431 480
imp 481 89
= 169 319
imp 483 89
all 484
imp 485 89
v n6
* 168 487
s 488
= 7 489
imp 490 89
all 491
imp 492 89
v n7
* 1 489
+ 495 5
= 494 496
imp 497 89
all 498
imp 499 89
imp 500 89
imp 493 501
imp 502 89
= 112 496
imp 504 89
all 505
imp 506 89
imp 507 89
imp 493 508
imp 509 89
imp 503 510
imp 486 511
all 512
all 513
imp 514 89
imp 482 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 468 520
imp 475 521
imp 464 522
all 523
all 524
all 525
all 526
imp 264 318
all 528
all 529
all 530
all 531
imp 200 334
all 533
all 534
s 127
+ 536 1
s 319
= 537 538
imp 539 89
all 540
imp 541 89
* 536 5
+ 543 112
= 544 319
* 536 1
+ 546 17
= 547 319
imp 548 204
imp 545 549
imp 542 550
all 551
all 552
all 553
all 554
all 555
all 556
= 169 222
imp 558 89
all 559
imp 560 89
+ 227 17
= 562 127
imp 563 89
all 564
imp 565 89
imp 566 89
imp 561 567
imp 568 89
= 228 127
imp 570 89
all 571
imp 572 89
imp 573 89
imp 226 574
imp 575 89
imp 576 104
imp 569 577
all 578
all 579
all 580
all 581
imp 264 255
all 583
all 584
all 585
all 586
= 7 399
imp 588 89
all 589
imp 590 89
+ 432 5
= 319 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 591 597
imp 598 89
imp 599 104
imp 440 600
all 601
all 602
all 603
all 604
all 605
= 169 127
imp 607 89
all 608
imp 609 89
* 168 494
s 611
= 7 612
imp 613 89
all 614
imp 615 89
v n8
* 1 612
+ 618 5
= 617 619
imp 620 89
all 621
imp 622 89
imp 623 89
imp 616 624
imp 625 89
= 7 336
imp 627 89
all 628
imp 629 89
* 1 336
+ 631 5
= 112 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 630 637
imp 638 89
imp 626 639
imp 610 640
all 641
all 642
imp 643 89
all 644
imp 645 89
imp 468 646
all 647
= 25 17
imp 649 89
all 650
imp 651 89
hyp
spec 647 5 653
spec 92 5 653
mp 652 654 655
intro 656
= 169 536
imp 658 89
all 659
imp 660 89
imp 661 640
all 662
all 663
imp 664 89
all 665
imp 666 89
imp 394 667
imp 647 668
all 669
= 2 17
imp 671 89
all 672
imp 673 89
= 169 0
imp 675 89
all 676
imp 677 89
* 168 127
s 679
= 7 680
imp 681 89
all 682
imp 683 89
* 1 680
+ 685 5
= 112 686
imp 687 89
all 688
imp 689 89
imp 690 89
imp 684 691
imp 692 89
imp 503 693
imp 678 694
all 695
all 696
imp 697 89
all 698
imp 699 89
imp 674 700
ind 647
= 487 632
imp 703 89
all 704
imp 705 89
imp 706 89
imp 630 707
imp 708 89
= 0 257
imp 710 89
all 711
imp 712 89
imp 713 89
imp 246 714
imp 715 89
imp 709 716
imp 678 717
all 718
all 719
spec 698 0 653
= 169 17
imp 722 89
all 723
imp 724 89
spec 181 5 653
+ 222 1
= 727 0
imp 728 89
all 729
imp 730 89
= 727 5
imp 732 89
all 733
imp 734 89
imp 97 735
imp 731 736
= 537 17
imp 738 89
all 739
imp 740 89
= 537 5
imp 742 89
all 743
imp 744 89
imp 108 745
imp 741 746
all 747
spec 125 6 653
spec 748 0 749
spec 737 5 750
mp 678 751 653
spec 97 5 653
mp 674 752 753
mp 725 726 754
intro 755
dne 756
intro 757
intro 758
gen 759
gen 760
mp 720 721 761
intro 762
intro 763
mp 701 702 764
mp 468 653 653
= 169 538
imp 767 89
all 768
imp 769 89
* 168 617
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n9
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 510
imp 770 787
all 788
all 789
imp 790 89
all 791
imp 792 89
* 222 487
s 794
= 7 795
imp 796 89
all 797
imp 798 89
* 1 795
+ 800 5
= 494 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 799 806
imp 807 89
imp 808 89
all 809
imp 626 89
all 811
imp 812 89
= 777 257
imp 814 89
all 815
imp 816 89
imp 817 89
imp 246 818
imp 819 89
imp 820 89
all 821
imp 822 89
all 823
spec 274 319 653
spec 824 127 825
spec 813 5 826
s 487
= 169 828
imp 829 89
all 830
imp 831 89
* 168 777
s 833
= 7 834
imp 835 89
all 836
imp 837 89
v n10
* 1 834
+ 840 5
= 839 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 838 846
imp 847 89
= 112 619
imp 849 89
all 850
imp 851 89
imp 852 89
imp 616 853
imp 854 89
imp 848 855
imp 832 856
all 857
all 858
imp 859 89
all 860
imp 861 89
* 536 319
s 863
= 169 864
imp 865 89
all 866
imp 867 89
* 1 864
+ 869 17
= 5 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 868 875
imp 876 89
= 169 487
imp 878 89
all 879
imp 880 89
= 319 619
imp 882 89
all 883
imp 884 89
imp 885 89
imp 616 886
imp 887 89
imp 888 855
imp 881 889
all 890
all 891
imp 892 89
imp 877 893
imp 894 89
imp 895 89
all 896
= 216 319
imp 898 89
all 899
imp 900 89
= 8 319
imp 902 89
all 903
imp 904 89
= 59 487
imp 906 89
all 907
imp 908 89
imp 905 909
imp 279 910
all 911
* 538 487
s 913
= 169 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 17
= 5 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
= 169 494
imp 928 89
all 929
imp 930 89
= 487 779
imp 932 89
all 933
imp 934 89
imp 935 89
imp 776 936
imp 937 89
= 112 779
imp 939 89
all 940
imp 941 89
imp 942 89
imp 776 943
imp 944 89
imp 938 945
imp 931 946
all 947
all 948
imp 949 89
imp 927 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 905 955
imp 912 956
imp 901 957
= 216 487
imp 959 89
all 960
imp 961 89
= 59 494
imp 963 89
all 964
imp 965 89
imp 468 966
imp 279 967
all 968
= 8 487
imp 970 89
all 971
imp 972 89
* 222 494
s 974
= 169 975
imp 976 89
all 977
imp 978 89
* 1 975
+ 980 17
= 5 981
imp 982 89
all 983
imp 984 89
imp 985 89
imp 979 986
imp 987 89
= 494 841
imp 989 89
all 990
imp 991 89
imp 992 89
imp 838 993
imp 994 89
= 112 841
imp 996 89
all 997
imp 998 89
imp 999 89
imp 838 1000
imp 1001 89
imp 995 1002
imp 486 1003
all 1004
all 1005
imp 1006 89
imp 988 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
imp 973 1012
imp 969 1013
imp 962 1014
all 1015
= 617 496
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 493 1021
imp 1022 89
imp 1023 510
imp 486 1024
all 1025
all 1026
imp 1027 89
imp 482 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 468 1033
imp 475 1034
imp 464 1035
all 1036
all 1037
spec 526 5 653
spec 1038 112 1039
spec 1016 17 1040
spec 958 1 1041
mp 314 1042 653
= 8 494
imp 1044 89
all 1045
imp 1046 89
imp 1047 909
imp 279 1048
spec 1049 1 653
mp 279 1050 653
= 128 487
imp 1052 89
all 1053
imp 1054 89
= 25 319
imp 1056 89
all 1057
imp 1058 89
+ 319 1
= 1060 5
imp 1061 89
all 1062
imp 1063 89
imp 1064 108
imp 1059 1065
spec 125 1 653
spec 124 112 1067
spec 1066 319 1068
mp 318 1069 653
mp 1055 1070 653
mp 973 1051 1071
intro 1072
intro 1073
gen 1074
mp 326 1043 1075
+ 494 1
= 1077 127
imp 1078 89
all 1079
imp 1080 89
= 25 617
imp 1082 89
all 1083
imp 1084 89
+ 617 1
= 1086 5
imp 1087 89
all 1088
imp 1089 89
imp 1090 108
imp 1085 1091
spec 124 487 1067
spec 1092 112 1093
* 536 494
s 1095
= 7 1096
imp 1097 89
all 1098
imp 1099 89
* 1 1096
+ 1101 5
= 617 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1100 1107
imp 1108 89
= 8 617
imp 1110 89
all 1111
imp 1112 89
imp 1109 1113
= 8 777
imp 1115 89
all 1116
imp 1117 89
imp 786 1118
all 1119
= 839 257
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 246 1125
imp 1126 89
= 8 839
imp 1128 89
all 1129
imp 1130 89
imp 1127 1131
all 1132
all 1133
spec 531 487 653
spec 1134 319 1135
spec 1120 17 1136
spec 1114 1 1137
mp 808 1138 653
mp 1047 1094 1139
mp 1081 1140 653
mp 318 1076 1141
s 494
= 169 1143
imp 1144 89
all 1145
imp 1146 89
* 168 839
s 1148
= 7 1149
imp 1150 89
all 1151
imp 1152 89
v n11
* 1 1149
+ 1155 5
= 1154 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1153 1161
imp 1162 89
imp 1163 945
imp 1147 1164
all 1165
all 1166
imp 1167 89
all 1168
imp 1169 89
spec 1168 1 653
= 5 319
imp 1172 89
= 727 494
imp 1174 89
all 1175
imp 1176 89
* 222 617
s 1178
= 7 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 5
= 487 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
= 127 1185
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
imp 1183 1197
imp 1198 89
imp 1192 1199
imp 1177 1200
= 169 617
imp 1202 89
all 1203
imp 1204 89
= 319 841
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 838 1210
imp 1211 89
imp 995 1212
imp 1205 1213
all 1214
spec 1215 5 653
spec 1201 1 1216
mp 881 1217 653
* 222 839
s 1219
= 7 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 5
= 1154 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
imp 1233 1192
imp 1177 1234
* 168 1154
s 1236
= 7 1237
imp 1238 89
all 1239
imp 1240 89
v n12
* 1 1237
+ 1243 5
= 1242 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1241 1249
imp 1250 89
imp 1251 995
imp 1205 1252
all 1253
spec 1254 5 653
spec 1235 1 1255
mp 881 1256 653
mp 848 1257 653
mp 888 1218 1258
intro 1259
= 25 487
imp 1261 89
all 1262
imp 1263 89
= 17 1
imp 1265 89
imp 1266 735
imp 121 1267
spec 210 5 653
spec 1268 319 1269
= 727 6
imp 1271 89
all 1272
imp 1273 89
imp 1274 121
spec 382 5 653
spec 1275 319 1276
mp 832 1277 653
mp 1264 1270 1278
mp 1173 1279 653
mp 881 1260 1280
mp 855 653 1281
intro 1282
* 6 617
s 1284
= 169 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 17
= 127 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
= 1 17
refl 5
law 1300
subst 1299 5 319 653 1301
* 828 777
s 1303
= 7 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 5
= 839 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
* 1143 617
s 1318
= 7 1319
imp 1320 89
all 1321
imp 1322 89
* 1 1319
+ 1324 5
= 127 1325
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
imp 1323 1330
imp 1331 89
= 537 1304
imp 1333 89
all 1334
imp 1335 89
+ 1309 127
= 839 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1336 1342
imp 1343 89
+ 538 1
* 1143 839
s 1346
= 1345 1347
imp 1348 89
all 1349
imp 1350 89
* 1 1347
+ 1352 319
= 1154 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1351 1358
imp 1359 89
= 7 1347
imp 1361 89
all 1362
imp 1363 89
+ 1352 5
= 1154 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
= 127 1
imp 1372 1373
imp 1360 1374
s 617
* 1376 1154
s 1377
= 169 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 17
= 1242 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
= 7 1378
imp 1392 89
all 1393
imp 1394 89
+ 1383 5
= 1242 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1395 1401
imp 1402 89
imp 1403 104
imp 1391 1404
all 1405
* 222 1242
s 1407
= 169 1408
imp 1409 89
all 1410
imp 1411 89
v n13
* 1 1408
+ 1414 17
= 1413 1415
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1412 1420
imp 1421 89
= 7 1408
imp 1423 89
all 1424
imp 1425 89
+ 1414 5
= 1413 1427
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
imp 1426 1432
imp 1433 89
imp 1434 104
imp 1422 1435
all 1436
all 1437
v n14
= 1439 433
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 431 1444
imp 1445 89
= 1439 592
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 591 1451
imp 1452 89
imp 1453 104
imp 1446 1454
all 1455
all 1456
all 1457
spec 605 777 653
spec 1458 617 1459
spec 1438 319 1460
spec 1406 112 1461
spec 1375 1 1462
mp 1344 1463 653
mp 1317 1464 653
subst 1332 112 1 1465 653
intro 1466
* 6 839
s 1468
= 169 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 17
= 1154 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
= 1 487
refl 319
law 1484
subst 1483 319 5 1302 1485
subst 1482 5 319 1486 653
mp 1317 1467 1487
subst 1298 319 5 1302 1488
mp 855 653 1489
intro 1490
mp 1173 1283 1491
intro 1492
dne 1493
intro 1494
intro 1495
gen 1496
gen 1497
mp 859 1171 1498
intro 1499
intro 1500
mp 892 653 653
intro 1502
intro 1503
mp 894 653 1504
intro 1505
dne 1506
mp 892 1501 1507
intro 1508
mp 877 653 653
intro 1510
intro 1511
mp 894 653 1512
intro 1513
dne 1514
mp 877 1509 1515
intro 1516
mp 895 1517 653
mp 1170 653 1518
intro 1519
gen 1520
mp 897 1142 1521
intro 1522
dne 1523
mp 862 653 1524
intro 1525
gen 1526
mp 810 827 1527
intro 1528
dne 1529
mp 793 653 1530
intro 1531
gen 1532
mp 645 766 1533
intro 1534
dne 1535
intro 1536
= 25 168
imp 1538 89
all 1539
imp 1540 89
imp 186 108
imp 1541 1542
spec 124 193 1067
spec 1543 17 1544
spec 102 1 653
mp 102 1545 1546
mp 394 1547 653
mp 468 1537 1548
intro 1549
intro 1550
gen 1551
mp 670 765 1552
mp 648 657 1553
intro 1554
intro 1555
intro 1556
gen 1557
gen 1558
gen 1559
gen 1560
intro 1561
+ 441 5
= 1563 319
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 591 1568
imp 1569 89
+ 441 17
= 1571 319
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
imp 431 1576
imp 1577 89
= 727 864
imp 1579 89
all 1580
imp 1581 89
* 864 1
+ 1583 112
= 1584 487
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1582 1589
imp 1590 89
= 7 864
imp 1592 89
all 1593
imp 1594 89
+ 1583 5
= 1596 487
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
imp 1595 1601
imp 1602 89
imp 1603 1265
imp 1591 1604
* 914 1
+ 1606 17
= 1607 494
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 918 1612
imp 1613 89
= 7 914
imp 1615 89
all 1616
imp 1617 89
+ 1606 5
= 1619 494
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1618 1624
imp 1625 89
imp 1626 104
imp 1614 1627
all 1628
= 562 617
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 561 1634
imp 1635 89
= 228 617
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
imp 226 1641
imp 1642 89
imp 1643 104
imp 1636 1644
all 1645
all 1646
spec 581 127 653
spec 1647 241 1648
spec 1629 5 1649
spec 1605 1 1650
+ 869 5
= 487 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1595 1657
imp 1658 89
imp 1659 1603
* 489 1
+ 1661 5
= 1662 494
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 493 1667
imp 1668 89
imp 503 1669
all 1670
= 617 257
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 246 1676
imp 1677 89
= 248 617
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
imp 246 1683
imp 1684 89
imp 1678 1685
all 1686
all 1687
spec 586 127 653
spec 1688 112 1689
spec 1671 17 1690
spec 1660 5 1691
mp 440 1692 653
mp 1578 1651 1693
spec 1660 1 1691
mp 599 1695 653
mp 1570 1694 1696
intro 1697
intro 1698
gen 1699
gen 1700
gen 1701
gen 1702
gen 1703
mp 606 1562 1704
intro 1705
mp 246 653 653
intro 1707
intro 1708
mp 263 653 1709
intro 1710
dne 1711
mp 246 653 1712
mp 261 653 653
intro 1714
intro 1715
mp 263 653 1716
intro 1717
dne 1718
spec 1573 1 653
* 399 5
+ 1721 17
= 1722 1
= 1 319
refl 127
law 1725
subst 1724 127 257 653 1726
= 1722 42
= 441 432
spec 66 242 653
spec 1729 1 1730
refl 248
law 1732
subst 1728 247 256 1731 1733
subst 1723 257 127 1727 1734
mp 249 1720 1735
intro 1736
mp 1575 653 1737
intro 1738
gen 1739
mp 260 1719 1740
intro 1741
dne 1742
mp 252 1713 1743
intro 1744
intro 1745
gen 1746
gen 1747
gen 1748
gen 1749
mp 587 1706 1750
intro 1751
imp 548 89
all 1753
= 112 17
+ 543 17
= 544 1756
+ 1 127
+ 1 112
= 1758 1759
= 127 112
imp 1760 1761
+ 1 319
= 1763 13
= 319 5
imp 1764 1765
all 1766
spec 46 112 653
spec 1767 17 1768
spec 1762 543 1769
* 538 17
+ 1771 127
= 1772 1
= 487 1
* 538 1
+ 1775 112
+ 1771 112
= 1776 1777
= 1 5
imp 468 1265
imp 121 1780
spec 214 5 653
spec 1781 1 1782
= 727 538
imp 1784 89
all 1785
imp 1786 89
= 537 828
imp 1788 89
all 1789
imp 1790 89
* 538 5
+ 1792 112
= 1793 487
+ 1775 127
= 1795 487
imp 1796 204
imp 1794 1797
imp 1791 1798
= 1345 1143
imp 1800 89
all 1801
imp 1802 89
* 828 5
+ 1804 127
= 1805 494
* 828 1
+ 1807 319
= 1808 494
imp 1809 204
imp 1806 1810
imp 1803 1811
all 1812
+ 828 1
= 1814 1376
imp 1815 89
all 1816
imp 1817 89
* 1143 5
+ 1819 319
= 1820 617
* 1143 1
+ 1822 17
= 1823 617
imp 1824 204
imp 1821 1825
imp 1818 1826
all 1827
all 1828
s 777
= 537 1830
imp 1831 89
all 1832
imp 1833 89
* 1376 5
+ 1835 112
= 1836 777
* 1376 1
+ 1838 17
= 1839 777
imp 1840 204
imp 1837 1841
imp 1834 1842
all 1843
all 1844
all 1845
= 544 839
= 547 839
imp 1848 204
imp 1847 1849
imp 542 1850
all 1851
all 1852
all 1853
all 1854
spec 556 319 653
spec 1855 127 1856
spec 1846 17 1857
spec 1829 112 1858
spec 1813 1 1859
spec 1799 5 1860
mp 1787 1861 653
mp 548 1862 653
mp 545 1863 653
mp 108 1783 1864
= 1345 828
imp 1866 89
all 1867
imp 1868 89
= 1772 487
= 1776 487
imp 1871 468
imp 1870 1872
imp 1869 1873
= 1814 1143
imp 1875 89
all 1876
imp 1877 89
+ 1804 319
= 1879 494
+ 1807 127
= 1881 494
imp 1882 204
imp 1880 1883
imp 1878 1884
all 1885
+ 1143 1
= 1887 1376
imp 1888 89
all 1889
imp 1890 89
+ 1819 487
= 1892 617
imp 1893 1825
imp 1891 1894
all 1895
all 1896
spec 1846 112 1857
spec 1897 17 1898
spec 1886 5 1899
spec 1874 1 1900
mp 542 1901 653
mp 545 1902 653
mp 548 1903 653
mp 204 1865 1904
subst 1299 5 1 1905 1301
refl 1
law 1907
subst 1779 1 5 1906 1908
refl 1756
law 1910
subst 1778 5 1 1909 1911
= 1 1793
refl 547
law 1914
subst 1913 547 319 653 1915
subst 1774 547 1756 1912 1916
subst 1773 319 1756 1917 653
mp 1757 1770 1918
mp 1755 653 1919
intro 1920
gen 1921
mp 1754 653 1922
intro 1923
dne 1924
mp 37 653 1925
intro 1926
gen 1927
mp 565 653 1928
intro 1929
dne 1930
intro 1931
mp 573 653 653
intro 1933
intro 1934
mp 575 653 1935
intro 1936
dne 1937
mp 573 1932 1938
intro 1939
mp 226 653 653
intro 1941
intro 1942
mp 575 653 1943
intro 1944
dne 1945
mp 226 1940 1946
intro 1947
mp 576 1948 653
intro 1949
mp 566 653 653
intro 1951
intro 1952
mp 568 653 1953
intro 1954
dne 1955
mp 566 1950 1956
intro 1957
mp 561 653 653
intro 1959
intro 1960
mp 568 653 1961
intro 1962
dne 1963
mp 561 1958 1964
intro 1965
mp 569 1966 653
intro 1967
intro 1968
gen 1969
gen 1970
gen 1971
gen 1972
mp 582 1752 1973
intro 1974
s 1772
+ 1976 1
= 1977 1772
imp 1978 89
all 1979
imp 1980 89
spec 181 544 653
+ 1793 1
= 1983 1772
imp 1984 89
all 1985
imp 1986 89
= 1977 1793
imp 1988 89
all 1989
imp 1990 89
* 828 112
+ 1992 319
s 1993
+ 1994 1
* 828 17
+ 1996 127
= 1995 1997
imp 1998 89
all 1999
imp 2000 89
+ 1997 1
= 2002 5
imp 2003 89
all 2004
imp 2005 89
= 1995 5
imp 2007 89
all 2008
imp 2009 89
imp 2006 2010
imp 2001 2011
* 1143 127
+ 2013 487
s 2014
+ 2015 1
= 2016 17
imp 2017 89
all 2018
imp 2019 89
= 2016 5
imp 2021 89
all 2022
imp 2023 89
imp 108 2024
imp 2020 2025
all 2026
s 544
spec 125 2028 653
spec 2027 547 2029
spec 2012 544 2030
+ 1771 538
+ 2032 1
= 2033 1793
imp 2034 89
all 2035
imp 2036 89
= 1977 2032
imp 2038 89
all 2039
imp 2040 89
+ 1992 828
= 1995 2042
imp 2043 89
all 2044
imp 2045 89
+ 2042 1
= 2047 5
imp 2048 89
all 2049
imp 2050 89
imp 2051 2010
imp 2046 2052
+ 543 536
spec 2027 2054 2029
spec 2053 547 2055
+ 1771 536
+ 2057 1
= 2058 2032
imp 2059 89
all 2060
imp 2061 89
= 1977 2057
imp 2063 89
all 2064
imp 2065 89
+ 1992 538
= 1995 2067
imp 2068 89
all 2069
imp 2070 89
+ 2067 1
= 2072 5
imp 2073 89
all 2074
imp 2075 89
imp 2076 2010
imp 2071 2077
+ 543 222
spec 2027 2079 2029
spec 2078 2054 2080
= 2028 2079
= 1976 1
imp 2083 2010
spec 110 2028 653
spec 2084 2079 2085
= 1 2057
addS 543 112
law 2088
refl 2079
law 2090
subst 2087 2079 2028 2089 2091
mp 2082 2086 2092
mp 2066 2081 2093
+ 1771 1
= 2095 1771
imp 2096 89
all 2097
imp 2098 89
+ 1992 1
= 2100 1992
imp 2101 89
all 2102
imp 2103 89
= 1345 5
imp 2105 89
all 2106
imp 2107 89
+ 1992 5
= 2072 2109
imp 2110 89
all 2111
imp 2112 89
imp 2108 2113
imp 2104 2114
+ 2013 1
= 2116 2013
imp 2117 89
all 2118
imp 2119 89
+ 2013 17
+ 2121 1
+ 2013 5
= 2122 2123
imp 2124 89
all 2125
imp 2126 89
imp 108 2127
imp 2120 2128
all 2129
* 1376 319
+ 2131 1
= 2132 112
imp 2133 89
all 2134
imp 2135 89
+ 2131 17
+ 2137 1
= 2138 135
imp 2139 89
all 2140
imp 2141 89
imp 108 2142
imp 2136 2143
all 2144
all 2145
spec 144 543 653
spec 2146 543 2147
spec 2130 222 2148
spec 2115 536 2149
spec 92 543 653
mp 2099 2150 2151
mp 542 2152 653
mp 2062 2094 2153
mp 2041 2056 2154
+ 1792 1
= 2156 1793
imp 2157 89
all 2158
imp 2159 89
= 2033 1792
imp 2161 89
all 2162
imp 2163 89
= 2047 1996
imp 2165 89
all 2166
imp 2167 89
+ 1996 1
= 2169 5
imp 2170 89
all 2171
imp 2172 89
imp 2173 2051
imp 2168 2174
+ 2013 1143
+ 2176 1
= 2177 17
imp 2178 89
all 2179
imp 2180 89
= 2177 5
imp 2182 89
all 2183
imp 2184 89
imp 108 2185
imp 2181 2186
all 2187
spec 125 2054 653
spec 2188 546 2189
spec 2175 547 2190
* 538 168
+ 2192 1
= 2193 1792
imp 2194 89
all 2195
imp 2196 89
= 2033 2192
imp 2198 89
all 2199
imp 2200 89
* 828 222
= 2047 2202
imp 2203 89
all 2204
imp 2205 89
+ 2202 1
= 2207 5
imp 2208 89
all 2209
imp 2210 89
imp 2211 2051
imp 2206 2212
* 536 6
spec 2188 2214 2189
spec 2213 546 2215
= 2054 2214
= 2032 1
imp 2218 2051
spec 110 2054 653
spec 2219 2214 2220
= 1 2192
mulS 536 5
law 2223
refl 2214
law 2225
subst 2222 2214 2054 2224 2226
mp 2217 2221 2227
mp 2201 2216 2228
= 1345 538
imp 2230 89
all 2231
imp 2232 89
= 1814 828
imp 2234 89
all 2235
imp 2236 89
= 2207 1804
imp 2238 89
all 2239
imp 2240 89
imp 735 2241
imp 2237 2242
= 1887 1143
imp 2244 89
all 2245
imp 2246 89
* 1143 17
+ 2248 1
= 2249 1819
imp 2250 89
all 2251
imp 2252 89
imp 108 2253
imp 2247 2254
all 2255
+ 1376 1
= 2257 112
imp 2258 89
all 2259
imp 2260 89
* 1376 17
+ 2262 1
= 2263 148
imp 2264 89
all 2265
imp 2266 89
imp 108 2267
imp 2261 2268
all 2269
all 2270
spec 157 536 653
spec 2271 536 2272
spec 2256 6 2273
spec 2243 1 2274
spec 92 536 653
mp 2233 2275 2276
mp 186 2277 653
mp 2197 2229 2278
mp 2164 2191 2279
= 547 547
spec 2158 17 653
mp 2281 2282 1915
intro 2283
mp 2160 2280 2284
mp 2037 2155 2285
mp 1991 2031 2286
= 547 544
= 1793 1
imp 2289 2006
spec 110 547 653
spec 2290 544 2291
= 1 1772
refl 544
law 2294
subst 2293 544 319 653 2295
subst 2289 319 544 2296 653
mp 2288 2292 2297
mp 1987 2287 2298
mp 1981 1982 2299
intro 2300
imp 204 89
spec 534 1 653
spec 533 5 2303
mp 2302 2304 653
mp 186 2301 2305
intro 2306
dne 2307
intro 2308
intro 2309
intro 2310
gen 2311
gen 2312
gen 2313
gen 2314
gen 2315
gen 2316
mp 557 1975 2317
intro 2318
imp 1779 89
spec 210 1 653
spec 209 5 2321
imp 121 89
imp 2323 468
spec 206 5 653
spec 2324 1 2325
mp 200 2326 653
mp 204 2322 2327
imp 1265 121
spec 110 5 653
spec 2329 1 2330
subst 1779 1 5 653 1908
mp 104 2331 2332
mp 108 653 2333
intro 2334
mp 2320 2328 2335
intro 2336
gen 2337
gen 2338
mp 535 2319 2339
intro 2340
+ 5 256
= 2342 127
spec 1057 256 653
* 5 399
+ 17 2345
= 2346 1
= 25 42
spec 15 5 653
spec 2348 256 2349
subst 2347 257 127 1727 2350
mp 2343 2344 2351
intro 2352
mp 1059 653 2353
intro 2354
gen 2355
mp 260 1719 2356
intro 2357
dne 2358
intro 2359
gen 2360
gen 2361
gen 2362
gen 2363
mp 532 2341 2364
intro 2365
= 7 127
imp 2367 89
all 2368
imp 2369 89
* 6 319
s 2371
* 2372 1
* 864 17
s 2374
= 2373 2375
imp 2376 89
all 2377
imp 2378 89
imp 2370 2379
all 2380
imp 2381 89
all 2382
imp 204 323
imp 279 2384
all 2385
* 6 487
s 2387
* 2388 1
* 795 17
s 2390
= 2389 2391
imp 2392 89
all 2393
imp 2394 89
imp 394 2395
all 2396
imp 2397 89
all 2398
imp 2399 89
imp 2386 2400
imp 314 2401
spec 413 17 653
spec 2402 5 2403
mp 464 2404 653
mp 475 2405 653
+ 869 112
= 5 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 1582 2412
imp 2413 89
imp 626 855
imp 881 2415
all 2416
all 2417
imp 2418 89
imp 2414 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
s 1721
* 398 319
+ 2426 17
* 2425 2427
+ 319 2428
= 2429 433
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 431 2434
imp 2435 89
* 914 112
s 2437
* 913 494
+ 2439 127
* 2438 2440
+ 494 2441
= 2442 496
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 493 2447
imp 2448 89
imp 503 2449
imp 486 2450
all 2451
all 2452
imp 2453 89
imp 2436 2454
imp 2455 89
s 247
* 241 127
+ 2458 5
* 2457 2459
+ 127 2460
spec 2422 2461 653
= 25 398
imp 2463 89
all 2464
imp 2465 89
imp 121 1274
spec 175 5 653
spec 2467 241 2468
= 128 398
imp 2470 89
all 2471
imp 2472 89
= 25 127
imp 2474 89
all 2475
imp 2476 89
= 113 319
imp 2478 89
all 2479
imp 2480 89
imp 1064 121
imp 2481 2482
= 128 17
imp 2484 89
all 2485
imp 2486 89
= 128 5
imp 2488 89
all 2489
imp 2490 89
imp 108 2491
imp 2487 2492
all 2493
spec 125 5 653
spec 2494 112 2495
spec 2483 241 2496
mp 2477 2497 653
* 51 127
+ 2499 1
= 2500 398
imp 2501 89
all 2502
imp 2503 89
= 128 2499
imp 2505 89
all 2506
imp 2507 89
* 51 319
= 1060 2509
imp 2510 89
all 2511
imp 2512 89
+ 2509 1
= 2514 5
imp 2515 89
all 2516
imp 2517 89
imp 2518 1064
imp 2513 2519
+ 487 1
= 2521 17
imp 2522 89
all 2523
imp 2524 89
= 2521 5
imp 2526 89
all 2527
imp 2528 89
imp 108 2529
imp 2525 2530
all 2531
* 51 112
spec 125 112 653
spec 2532 2533 2534
spec 2520 241 2535
= 112 2533
imp 1373 1064
spec 110 112 653
spec 2538 2533 2539
= 1 2499
spec 56 112 653
refl 2533
law 2543
subst 2541 2533 112 2542 2544
mp 2537 2540 2545
mp 2508 2536 2546
= 128 127
imp 2548 89
all 2549
imp 2550 89
= 216 222
imp 2552 89
all 2553
imp 2554 89
= 216 536
imp 2556 89
all 2557
imp 2558 89
= 2514 543
imp 2560 89
all 2561
imp 2562 89
imp 1064 2563
imp 2559 2564
= 216 538
imp 2566 89
all 2567
imp 2568 89
* 51 17
+ 2570 1
= 2571 1792
imp 2572 89
all 2573
imp 2574 89
imp 108 2575
imp 2569 2576
all 2577
= 2571 148
imp 2579 89
all 2580
imp 2581 89
imp 108 2582
imp 464 2583
all 2584
all 2585
spec 157 51 653
spec 2586 168 2587
spec 2578 112 2588
spec 2565 112 2589
spec 220 17 653
mp 2555 2590 2591
spec 92 112 653
mp 2551 2592 2593
mp 2504 2547 2594
mp 2473 2498 2595
mp 2466 2469 2596
mp 431 653 2597
* 1 2459
+ 2599 127
* 2600 242
+ 2601 5
= 2461 2602
spec 2431 2600 653
s 441
* 2605 2427
+ 319 2606
* 1 2427
+ 2608 319
* 2609 399
+ 2610 17
= 2607 2611
s 1583
* 863 487
+ 2614 5
* 2613 2615
+ 487 2616
* 1 2615
+ 2618 487
* 2619 864
+ 2620 5
= 2617 2621
all 2622
s 1606
* 913 17
+ 2625 5
* 2624 2626
+ 17 2627
* 1 2626
+ 2629 17
* 2630 914
+ 2631 5
= 2628 2632
all 2633
all 2634
spec 426 241 653
spec 2635 127 2636
spec 2623 5 2637
spec 2612 1 2638
mp 2603 2604 2639
intro 2640
mp 2433 2598 2641
intro 2642
mp 2436 653 2643
= 1661 2441
imp 2645 89
all 2646
imp 2647 89
= 617 981
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 979 2653
imp 2654 89
* 975 1
= 2656 5
imp 2657 89
all 2658
imp 2659 89
+ 617 5
= 2661 981
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
imp 979 2666
imp 2667 89
imp 2660 2668
imp 2655 2669
+ 2614 112
* 2375 2671
* 536 617
s 2673
= 169 2674
imp 2675 89
all 2676
imp 2677 89
* 1 2674
+ 2679 17
= 777 2680
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
imp 2678 2685
imp 2686 89
* 2674 1
= 2688 5
imp 2689 89
all 2690
imp 2691 89
+ 777 5
= 2693 2680
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2678 2698
imp 2699 89
imp 2692 2700
imp 2687 2701
all 2702
* 222 777
s 2704
= 169 2705
imp 2706 89
all 2707
imp 2708 89
* 1 2705
+ 2710 17
= 839 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2709 2716
imp 2717 89
* 2705 1
= 2719 5
imp 2720 89
all 2721
imp 2722 89
+ 839 5
= 2724 2711
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
imp 2709 2729
imp 2730 89
imp 2723 2731
imp 2718 2732
all 2733
all 2734
= 1154 433
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 431 2740
imp 2741 89
+ 1154 5
= 2743 433
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 431 2748
imp 2749 89
imp 445 2750
imp 2742 2751
all 2752
all 2753
all 2754
spec 459 487 653
spec 2755 319 2756
spec 2735 5 2757
spec 2703 1 2758
spec 2670 2672 2759
mp 503 2760 653
= 1661 2438
imp 2762 89
all 2763
imp 2764 89
* 828 494
s 2766
* 2767 127
s 2768
= 2656 2769
imp 2770 89
all 2771
imp 2772 89
* 2769 5
= 2656 2774
imp 2775 89
all 2776
imp 2777 89
imp 2773 2778
= 2688 17
imp 2780 89
all 2781
imp 2782 89
= 2688 69
imp 2784 89
all 2785
imp 2786 89
imp 2783 2787
all 2788
spec 379 2372 653
spec 2789 2375 2790
spec 2779 2671 2791
= 7 487
imp 2793 89
all 2794
imp 2795 89
* 6 494
s 2797
* 2798 1
= 2799 2769
imp 2800 89
all 2801
imp 2802 89
imp 2796 2803
spec 2804 5 653
mp 486 2805 653
mp 2765 2792 2806
mp 2648 2761 2807
intro 2808
intro 2809
gen 2810
gen 2811
mp 2453 2644 2812
intro 2813
mp 2456 2462 2814
intro 2815
mp 2424 653 2816
intro 2817
gen 2818
mp 2383 2406 2819
intro 2820
dne 2821
intro 2822
intro 2823
intro 2824
gen 2825
gen 2826
gen 2827
gen 2828
mp 527 2366 2829
intro 2830
mp 431 653 653
intro 2832
intro 2833
mp 439 653 2834
intro 2835
dne 2836
mp 431 653 2837
mp 437 653 653
intro 2839
intro 2840
mp 439 653 2841
intro 2842
dne 2843
+ 487 17
= 2845 2407
imp 2846 89
all 2847
imp 2848 89
= 1583 17
imp 2850 89
all 2851
+ 494 112
+ 919 127
= 2853 2854
imp 2855 89
all 2856
imp 2857 89
* 8 864
+ 2859 112
= 2845 2860
spec 2856 8 653
* 18 914
+ 2863 127
= 1759 2864
* 5 864
+ 2866 112
= 1 494
refl 487
law 2869
subst 2868 487 2867 653 2870
* 17 914
+ 2872 127
+ 2873 1
= 2874 2864
= 1 112
* 914 5
= 1 2877
refl 1583
law 2879
subst 2878 1583 17 653 2880
refl 17
law 2882
subst 2876 17 1583 2881 2883
+ 2873 2877
= 2885 1
* 127 319
* 1 2887
* 1 319
* 5 2887
* 5 319
+ 2891 112
+ 2890 2892
+ 5 2893
+ 2889 2894
+ 2888 2895
+ 1 2896
= 1 2864
= 2864 1
+ 2890 2891
+ 5 2900
+ 2889 2901
+ 2888 2902
+ 1 2903
+ 2904 112
* 319 487
* 5 2906
* 5 487
* 17 2906
* 17 487
+ 2909 2910
+ 17 2911
+ 2908 2912
+ 2907 2913
+ 5 2914
+ 2915 127
= 2916 1
+ 2903 112
+ 1 2918
+ 2914 127
+ 5 2920
= 2921 8
= 2920 1
+ 2902 112
+ 2888 2924
+ 2913 127
+ 2907 2926
+ 2907 1
= 2927 2928
= 2926 1
+ 2901 112
+ 2889 2931
+ 2912 127
+ 2908 2933
+ 2908 1
= 2934 2935
= 2933 1
+ 2900 112
+ 5 2938
+ 2911 127
+ 17 2940
= 2941 25
+ 2911 1
+ 2910 1
+ 2909 2944
= 2943 2945
* 487 494
* 112 2947
+ 2948 5
+ 2949 1
+ 2948 8
= 2950 2951
all 2952
spec 23 2890 653
spec 2953 2891 2954
spec 2946 112 2955
refl 2939
law 2957
subst 2942 2938 2893 2956 2958
+ 2912 1
+ 17 2943
= 2960 2961
+ 112 8
= 159 2963
all 2964
spec 23 5 653
spec 2965 2900 2966
spec 2962 112 2967
subst 2937 2939 2894 2959 2968
refl 2932
law 2970
subst 2936 2931 2894 2969 2971
+ 2913 1
+ 2908 2960
= 2973 2974
* 17 494
+ 2976 5
+ 2977 1
+ 2976 8
= 2978 2979
all 2980
spec 23 2889 653
spec 2981 2901 2982
spec 2975 112 2983
subst 2930 2932 2895 2972 2984
refl 2925
law 2986
subst 2929 2924 2895 2985 2987
+ 2914 1
+ 2907 2973
= 2989 2990
* 17 2947
+ 2992 5
+ 2993 1
+ 2992 8
= 2994 2995
all 2996
spec 23 2888 653
spec 2997 2902 2998
spec 2991 112 2999
subst 2923 2925 2896 2988 3000
refl 2919
law 3002
subst 2922 2918 2896 3001 3003
+ 2915 1
+ 5 2989
= 3005 3006
spec 23 1 653
spec 22 2903 3008
spec 3007 112 3009
subst 2917 2919 2897 3004 3010
= 2864 1758
= 2863 1
+ 2887 319
+ 51 3014
* 13 3015
+ 5 17
+ 2906 487
+ 51 3018
* 3017 3019
= 3020 1
+ 2888 2889
+ 1 3022
+ 3023 2901
+ 2907 2908
+ 5 3025
+ 3026 2912
= 3027 1
+ 3022 2901
+ 1 3029
+ 3025 2912
+ 5 3031
= 3032 8
+ 3025 1
+ 2907 2935
= 3034 3035
spec 2997 2889 2998
spec 3036 2901 3037
refl 3030
law 3039
subst 3033 3029 2903 3038 3040
+ 3026 1
+ 5 3034
= 3042 3043
spec 22 3022 3008
spec 3044 2901 3045
subst 3028 3030 2904 3041 3046
* 1 3015
* 5 3015
+ 3048 3049
* 5 3019
* 17 3019
+ 3051 3052
= 3053 1
+ 3023 3049
+ 3026 3052
= 3056 3042
= 3052 1
* 5 51
* 5 3014
+ 3059 3060
* 17 51
* 17 3018
+ 3062 3063
= 3064 1
+ 5 3060
+ 17 3063
= 3067 25
+ 2906 1
* 17 3069
+ 2909 70
= 3070 3071
* 112 8
+ 148 368
= 3073 3074
all 3075
spec 74 5 653
spec 3076 2887 3077
spec 3072 319 3078
refl 3066
law 3080
subst 3068 3060 2900 3079 3081
+ 1 3063
= 3064 3083
spec 53 5 653
refl 3061
law 3086
subst 3084 3059 5 3085 3087
subst 3065 3066 2901 3082 3088
* 17 216
+ 3062 70
= 3090 3091
spec 3076 51 3077
spec 3092 3014 3093
subst 3058 3061 2901 3089 3094
refl 3055
law 3096
subst 3057 3049 2901 3095 3097
+ 1 3052
= 3053 3099
= 3051 1
* 1 3014
+ 52 3102
* 5 3018
+ 3059 3104
= 3105 1
+ 1 3102
+ 5 3104
= 3108 8
* 5 3069
+ 2907 59
= 3110 3111
spec 74 1 653
spec 73 2887 3113
spec 3112 319 3114
refl 3107
law 3116
subst 3109 3102 3022 3115 3117
+ 1 3104
= 3105 3119
spec 53 1 653
refl 3103
law 3122
subst 3120 52 1 3121 3123
subst 3106 3107 3023 3118 3124
* 5 216
+ 3059 59
= 3126 3127
spec 73 51 3113
spec 3128 3014 3129
subst 3101 3103 3023 3125 3130
refl 3050
law 3132
subst 3100 3048 3023 3131 3133
subst 3054 3055 3024 3098 3134
* 3017 1
+ 59 70
= 3136 3137
spec 80 1 653
spec 79 5 3139
spec 3138 3015 3140
subst 3021 3050 3024 3135 3141
subst 3021 3024 2904 3047 3142
* 13 864
* 3017 914
= 3145 3136
= 914 1
+ 3014 51
+ 3018 51
= 3149 1
+ 51 319
+ 2887 3151
+ 2906 216
+ 51 3069
= 3153 3154
+ 2947 8
+ 2947 1
+ 5 3157
= 3156 3158
all 3159
spec 34 2887 653
spec 3160 51 3161
spec 3155 319 3162
+ 319 51
+ 2887 3164
+ 487 51
+ 2906 3166
= 3167 3069
+ 1 487
= 2521 3169
spec 15 319 653
spec 3170 51 3171
refl 3165
law 3173
subst 3168 3164 3151 3172 3174
+ 3018 1
+ 2906 2521
= 3176 3177
+ 2947 5
+ 3179 1
= 3180 3156
all 3181
spec 23 2887 653
spec 3182 319 3183
spec 3178 51 3184
subst 3150 3165 3152 3175 3185
subst 3150 3152 3015 3163 3186
s 3014
= 1 3149
+ 3014 0
s 3190
+ 3018 0
s 3192
= 3193 193
add0 3014
law 3195
refl 3191
law 3197
subst 3194 3190 3014 3196 3198
addS 3014 0
law 3200
subst 3150 3191 3188 3199 3201
refl 3148
law 3203
subst 3189 3148 3188 3202 3204
= 914 193
= 913 1
+ 51 127
* 3208 319
* 3151 487
= 3210 1
+ 319 2887
spec 3170 2887 3171
+ 2509 2887
* 51 487
+ 3215 2906
+ 1 2906
= 3216 3217
spec 56 319 653
refl 3214
law 3220
subst 3218 2509 319 3219 3221
* 3151 1
* 319 1
+ 55 3224
= 3223 3225
+ 51 5
* 3227 1
+ 55 59
= 3228 3229
all 3230
spec 80 51 653
spec 3231 127 3232
spec 3226 319 3233
subst 3211 3214 3212 3222 3234
subst 3211 3212 3014 3213 3235
* 1 487
= 913 3237
= 538 1
+ 127 51
= 1060 1763
spec 15 127 653
spec 3241 51 3242
= 1 3164
= 3164 1
+ 127 0
s 3246
+ 319 0
s 3248
= 3249 193
add0 127
law 3251
refl 3247
law 3253
subst 3250 3246 127 3252 3254
addS 127 0
law 3256
subst 3245 3247 536 3255 3257
refl 3240
law 3259
subst 3244 3240 536 3258 3260
subst 3239 3240 3208 3243 3261
refl 863
law 3263
subst 3238 536 3208 3262 3264
subst 3207 3209 3014 3236 3265
refl 864
law 3267
subst 3206 863 3014 3266 3268
subst 3147 3188 3148 3205 3269
subst 3147 3148 3015 3187 3270
refl 3144
law 3272
subst 3146 864 3015 3271 3273
= 2863 919
spec 2348 1 2349
refl 2859
law 3277
subst 3275 8 13 3276 3278
subst 3013 3144 3016 3274 3279
subst 3013 3016 2904 3143 3280
refl 2860
law 3282
subst 3012 2859 2904 3281 3283
subst 2899 2905 2897 3011 3284
subst 2898 2860 2897 3285 3283
+ 2894 3023
+ 2910 127
+ 2909 3288
+ 17 3289
+ 3290 3026
= 3291 1
+ 2889 2893
+ 2888 3293
+ 1 3294
+ 5 3295
+ 2908 3289
+ 2907 3297
+ 5 3298
+ 17 3299
= 3300 1
+ 5 3294
+ 1 3302
+ 17 3298
+ 5 3304
= 3305 8
= 3304 1
+ 5 3293
+ 2888 3308
+ 17 3297
+ 2907 3310
= 3311 2928
+ 17 2935
+ 2908 25
= 3313 3314
+ 5 113
= 2963 3316
all 3317
spec 34 5 653
spec 3318 2889 3319
spec 3315 2893 3320
refl 3309
law 3322
subst 3312 3308 2895 3321 3323
+ 17 2928
+ 2907 25
= 3325 3326
spec 3318 2888 3319
spec 3327 3293 3328
subst 3307 3309 2896 3324 3329
refl 3303
law 3331
subst 3306 3302 2896 3330 3332
spec 3318 1 3319
spec 32 3294 3334
subst 3301 3303 2897 3333 3335
+ 2893 3023
+ 5 3337
+ 3289 3026
+ 17 3339
= 3340 25
= 3339 1
+ 2889 2892
+ 2888 3343
+ 1 3344
+ 2890 3345
+ 2908 3288
+ 2907 3347
+ 5 3348
+ 2909 3349
= 3350 1
+ 2890 3344
+ 1 3352
+ 2909 3348
+ 5 3354
= 3355 8
= 3354 1
+ 2890 3343
+ 2888 3358
+ 2909 3347
+ 2907 3360
= 3361 2928
+ 2909 2935
+ 2909 1
+ 2908 3364
= 3363 3365
+ 2948 1
+ 5 3367
= 2951 3368
all 3369
spec 34 2890 653
spec 3370 2889 3371
spec 3366 2892 3372
refl 3359
law 3374
subst 3362 3358 3293 3373 3375
+ 2909 2928
+ 2907 3364
= 3377 3378
spec 3370 2888 3371
spec 3379 3343 3380
subst 3357 3359 3294 3376 3381
refl 3353
law 3383
subst 3356 3352 3294 3382 3384
+ 2909 8
+ 5 3364
= 3386 3387
spec 3370 1 3371
spec 3388 3344 3389
subst 3351 3353 3295 3385 3390
+ 2892 3023
+ 2890 3392
+ 3288 3026
+ 2909 3394
= 3395 3364
= 3394 1
+ 2889 112
+ 2888 3398
+ 1 3399
+ 2891 3400
+ 2908 127
+ 2907 3402
+ 5 3403
+ 2910 3404
= 3405 1
+ 2891 3399
+ 1 3407
+ 2910 3403
+ 5 3409
= 3410 8
= 3409 1
+ 2891 3398
+ 2888 3413
+ 2910 3402
+ 2907 3415
= 3416 2928
+ 2910 2935
+ 2908 2944
= 3418 3419
* 112 494
+ 3421 8
+ 3421 1
+ 5 3423
= 3422 3424
all 3425
spec 34 2891 653
spec 3426 2889 3427
spec 3420 112 3428
refl 3414
law 3430
subst 3417 3413 3343 3429 3431
+ 2910 2928
+ 2907 2944
= 3433 3434
spec 3426 2888 3427
spec 3435 3398 3436
subst 3412 3414 3344 3432 3437
refl 3408
law 3439
subst 3411 3407 3344 3438 3440
+ 2910 8
+ 5 2944
= 3442 3443
spec 3426 1 3427
spec 3444 3399 3445
subst 3406 3408 3345 3441 3446
+ 112 3023
+ 2891 3448
+ 127 3026
+ 2910 3450
= 3451 2944
= 3450 1
+ 112 3022
+ 1 3454
+ 127 3025
+ 5 3456
= 3457 8
= 3456 1
+ 112 2889
+ 2888 3460
+ 127 2908
+ 2907 3462
= 3463 2928
= 128 1758
spec 15 112 653
spec 3465 2889 3466
refl 3461
law 3468
subst 3464 3460 3398 3467 3469
+ 127 2928
+ 2907 128
= 3471 3472
+ 319 8
+ 5 1060
= 3474 3475
all 3476
spec 34 112 653
spec 3477 2888 3478
spec 3473 2889 3479
subst 3459 3461 3399 3470 3480
refl 3455
law 3482
subst 3458 3454 3399 3481 3483
+ 127 8
+ 5 128
= 3485 3486
spec 3477 1 3478
spec 3487 3022 3488
subst 3453 3455 3400 3484 3489
refl 3449
law 3491
subst 3452 3448 3400 3490 3492
+ 3288 1
+ 2910 128
= 3494 3495
+ 3421 5
+ 3497 1
= 3498 3422
all 3499
spec 23 2891 653
spec 3500 112 3501
spec 3496 3023 3502
subst 3397 3449 3401 3493 3503
subst 3397 3401 3345 3447 3504
refl 3393
law 3506
subst 3396 3392 3345 3505 3507
+ 3289 1
+ 2909 3494
= 3509 3510
spec 2953 2892 2954
spec 3511 3023 3512
subst 3342 3393 3346 3508 3513
subst 3342 3346 3295 3391 3514
refl 3338
law 3516
subst 3341 3337 3295 3515 3517
+ 3290 1
+ 17 3509
= 3519 3520
spec 2965 2893 2966
spec 3521 3023 3522
subst 3292 3338 3296 3518 3523
subst 3292 3296 2897 3336 3524
+ 2894 1583
+ 3290 2877
= 3527 3519
= 2877 1
* 3015 1
* 3019 5
= 3531 1
* 3014 1
+ 55 3533
* 51 5
* 3018 5
+ 3535 3536
= 3537 1
+ 1 3533
+ 5 3536
= 3540 8
= 3536 1
* 2887 1
+ 3543 3224
* 2906 5
* 487 5
+ 3545 3546
= 3547 1
+ 2888 3224
+ 2907 3546
= 3550 2928
* 487 1
= 3552 3237
spec 66 319 653
spec 3553 1 3554
refl 3549
law 3556
subst 3551 3224 2889 3555 3557
+ 1 3546
= 3547 3559
= 3545 1
* 127 2889
* 319 2908
= 3563 1
* 1 127
* 3565 319
* 2891 1
* 5 3224
= 3567 3568
spec 86 1 653
spec 85 127 3570
spec 3569 319 3571
* 127 1
* 3573 319
* 319 5
* 3575 487
= 3576 3237
= 3224 2889
spec 66 127 653
spec 3578 1 3579
refl 3574
law 3581
subst 3577 3573 3565 3580 3582
= 1 3576
* 3575 1
* 319 59
= 3585 3586
* 3546 1
* 487 59
= 3588 3589
all 3590
spec 86 127 653
spec 3591 1 3592
spec 3587 319 3593
subst 3584 3574 3562 3594 3582
subst 3564 3574 3566 3583 3595
subst 3564 3566 2888 3572 3596
* 127 3224
* 319 3546
= 3599 3224
refl 3598
law 3601
subst 3600 3224 2889 3555 3602
* 2906 1
* 319 3552
= 3604 3605
spec 3591 319 3592
spec 3606 1 3607
subst 3561 3598 3562 3603 3608
subst 3561 3562 2888 3597 3609
refl 3544
law 3611
subst 3560 3543 2888 3610 3612
subst 3548 3549 3022 3558 3613
* 3018 1
+ 3604 3552
= 3615 3616
* 3179 1
* 2947 1
+ 3619 59
= 3618 3620
all 3621
spec 80 2887 653
spec 3622 319 3623
spec 3617 1 3624
subst 3542 3544 3022 3614 3625
refl 3539
law 3627
subst 3541 3533 3022 3626 3628
+ 1 3536
= 3537 3630
spec 56 1 653
refl 3534
law 3633
subst 3631 55 1 3632 3634
subst 3538 3539 3023 3629 3635
* 3019 1
+ 55 3615
= 3637 3638
spec 3231 3014 3232
spec 3639 1 3640
subst 3532 3534 3023 3636 3641
= 2877 64
subst 3643 864 3015 3271 2880
subst 3529 3530 3023 3642 3644
refl 3526
law 3646
subst 3528 1583 3023 3645 3647
+ 1 2877
= 2885 3649
= 2873 1
= 2873 1758
= 2872 1
= 2872 70
refl 2866
law 3655
subst 3654 864 3015 3271 3656
subst 3653 3049 2901 3095 3657
refl 2867
law 3659
subst 3652 2866 2901 3658 3660
subst 3651 2931 2894 2969 3661
+ 2867 1583
refl 3663
law 3664
subst 3650 2867 2894 3662 3665
subst 2886 3526 3287 3648 3666
subst 2886 3287 2897 3525 3667
subst 2886 2897 2860 3286 3668
subst 2875 1583 17 2884 3669
subst 2865 2867 487 2871 3670
mp 2861 2862 3671
intro 3672
mp 2858 653 3673
intro 3674
gen 3675
mp 2852 653 3676
intro 3677
dne 3678
mp 2849 653 3679
intro 3680
gen 3681
mp 436 2844 3682
intro 3683
dne 3684
mp 450 2838 3685
intro 3686
intro 3687
intro 3688
gen 3689
gen 3690
gen 3691
gen 3692
gen 3693
mp 460 2831 3694
intro 3695
s 543
* 127 112
+ 3698 17
* 3697 3699
+ 112 3700
= 3701 1
* 5 112
* 1 3703
* 17 112
* 1 3705
* 112 112
* 17 3707
* 1 3708
+ 17 3705
+ 5 3710
+ 3709 3711
+ 3706 3712
+ 3704 3713
+ 64 3714
* 5 3699
+ 3716 112
* 3717 536
+ 3718 17
= 1 3719
= 3719 1
+ 3709 3710
+ 3706 3722
+ 3704 3723
+ 64 3724
+ 3725 5
* 5 17
* 17 127
* 5 3728
* 112 127
* 5 3730
* 127 127
* 112 3732
* 5 3733
+ 112 3730
+ 3734 3735
+ 3731 3736
+ 3729 3737
+ 3727 3738
+ 3739 17
= 3740 1
+ 3724 5
+ 64 3742
+ 3738 17
+ 3727 3744
+ 3727 1
= 3745 3746
= 3744 1
+ 3723 5
+ 3704 3749
+ 3737 17
+ 3729 3751
+ 3729 1
= 3752 3753
= 3751 1
+ 3722 5
+ 3706 3756
+ 3736 17
+ 3731 3758
+ 3731 1
= 3759 3760
= 3758 1
+ 3710 5
+ 3709 3763
+ 3735 17
+ 3734 3765
+ 3734 1
= 3766 3767
= 3765 1
+ 5 3705
+ 17 3770
+ 112 25
+ 17 113
= 3772 3773
all 3487
spec 34 17 653
spec 3775 5 3776
spec 3774 3705 3777
+ 3705 5
+ 17 3779
+ 3730 17
+ 112 3781
= 3782 113
+ 3730 1
+ 1 3730
= 3784 3785
spec 15 3705 653
spec 3786 5 3787
refl 3780
law 3789
subst 3783 3779 3770 3788 3790
+ 3735 1
+ 112 3784
= 3792 3793
+ 127 5
+ 3795 1
= 3796 3485
all 3797
spec 23 17 653
spec 3798 3705 3799
spec 3794 5 3800
subst 3769 3780 3771 3791 3801
subst 3769 3771 3711 3778 3802
refl 3764
law 3804
subst 3768 3763 3711 3803 3805
+ 3736 1
+ 3734 3792
= 3807 3808
* 319 319
* 127 3810
* 17 3811
+ 3812 5
+ 3813 1
+ 3812 8
= 3814 3815
all 3816
spec 23 3709 653
spec 3817 3710 3818
spec 3809 5 3819
subst 3762 3764 3712 3806 3820
refl 3757
law 3822
subst 3761 3756 3712 3821 3823
+ 3737 1
+ 3731 3807
= 3825 3826
* 17 2887
+ 3828 5
+ 3829 1
+ 3828 8
= 3830 3831
all 3832
spec 23 3706 653
spec 3833 3722 3834
spec 3827 5 3835
subst 3755 3757 3713 3824 3836
refl 3750
law 3838
subst 3754 3749 3713 3837 3839
+ 3738 1
+ 3729 3825
= 3841 3842
* 112 319
* 17 3844
+ 3845 5
+ 3846 1
+ 3845 8
= 3847 3848
all 3849
spec 23 3704 653
spec 3850 3723 3851
spec 3843 5 3852
subst 3748 3750 3714 3840 3853
refl 3743
law 3855
subst 3747 3742 3714 3854 3856
+ 3739 1
+ 3727 3841
= 3858 3859
+ 3779 1
+ 3705 8
= 3861 3862
all 3863
spec 23 64 653
spec 3864 3724 3865
spec 3860 5 3866
subst 3741 3743 3715 3857 3867
= 3719 42
= 3718 1
+ 3706 17
+ 64 3871
+ 51 112
* 3872 3873
+ 3731 112
+ 3727 3875
* 3876 3208
= 3877 1
+ 64 3704
+ 3879 3723
+ 3727 3729
+ 3881 1
+ 3727 3753
= 3882 3883
spec 3864 3704 3865
spec 3884 3723 3885
* 64 3873
* 3871 3873
+ 3887 3888
* 3727 3208
* 3875 3208
+ 3890 3891
= 3892 1
+ 3879 3888
+ 3881 3891
= 3895 3882
= 3891 1
+ 3706 3709
+ 3898 3710
+ 3731 3734
+ 3900 1
+ 3731 3767
= 3901 3902
spec 3833 3709 3834
spec 3903 3710 3904
* 3706 3873
* 17 3873
+ 3906 3907
* 3731 3208
* 112 3208
+ 3909 3910
= 3911 1
+ 3898 3907
+ 3900 3910
= 3914 3901
= 3910 1
+ 3062 3705
* 112 51
+ 3918 3730
= 3919 3785
spec 53 17 653
refl 3917
law 3922
subst 3920 3062 17 3921 3923
* 112 216
+ 3918 368
= 3925 3926
* 127 8
* 127 5
+ 3929 3573
= 3928 3930
all 3931
spec 74 17 653
spec 3932 51 3933
spec 3927 112 3934
subst 3916 3917 3710 3924 3935
refl 3913
law 3937
subst 3915 3907 3710 3936 3938
+ 1 3910
= 3911 3940
= 3909 1
* 3706 51
* 3706 112
+ 3943 3944
* 3731 51
* 3731 127
+ 3946 3947
= 3948 1
+ 3706 3944
+ 3731 3947
= 3951 3760
= 3947 1
* 3705 112
* 1 3954
* 3730 127
* 5 3956
= 3957 59
* 3730 1
* 112 3573
= 3959 3960
* 3929 1
* 127 59
= 3962 3963
all 3964
spec 86 17 653
spec 3965 112 3966
spec 3961 112 3967
refl 3955
law 3969
subst 3958 3954 3708 3968 3970
* 3731 1
* 5 3959
= 3972 3973
spec 85 3705 3570
spec 3974 112 3975
subst 3953 3955 3709 3971 3976
refl 3950
law 3978
subst 3952 3944 3709 3977 3979
+ 1 3947
= 3948 3981
spec 53 3706 653
refl 3945
law 3984
subst 3982 3943 3706 3983 3985
subst 3949 3950 3898 3980 3986
* 3731 216
+ 3946 3972
= 3988 3989
* 3828 8
* 3828 5
* 3828 1
+ 3992 3993
= 3991 3994
all 3995
spec 74 3706 653
spec 3996 51 3997
spec 3990 112 3998
subst 3942 3945 3898 3987 3999
refl 3908
law 4001
subst 3941 3906 3898 4000 4002
subst 3912 3913 3899 3939 4003
* 3875 1
+ 3972 368
= 4005 4006
* 3829 1
+ 3993 59
= 4008 4009
all 4010
spec 80 3706 653
spec 4011 17 4012
spec 4007 3873 4013
subst 3897 3908 3899 4004 4014
subst 3897 3899 3723 3905 4015
refl 3894
law 4017
subst 3896 3888 3723 4016 4018
+ 1 3891
= 3892 4020
= 3890 1
* 64 51
* 64 112
+ 4023 4024
* 3727 51
* 3727 127
+ 4026 4027
= 4028 1
+ 64 4024
+ 3727 4027
= 4031 3746
* 3727 1
* 5 70
= 4033 4034
spec 85 5 3570
spec 4035 112 4036
refl 4030
law 4038
subst 4032 4024 3704 4037 4039
+ 1 4027
= 4028 4041
spec 53 64 653
refl 4025
law 4044
subst 4042 4023 64 4043 4045
subst 4029 4030 3879 4040 4046
* 3727 216
+ 4026 4033
= 4048 4049
* 3705 8
* 3705 5
* 3705 1
+ 4052 4053
= 4051 4054
all 4055
spec 74 64 653
spec 4056 51 4057
spec 4050 112 4058
subst 4022 4025 3879 4047 4059
refl 3889
law 4061
subst 4021 3887 3879 4060 4062
subst 3893 3894 3880 4019 4063
* 3876 1
+ 4033 4005
= 4065 4066
* 3779 1
+ 4053 59
= 4068 4069
all 4070
spec 80 64 653
spec 4071 3871 4072
spec 4067 3873 4073
subst 3878 3889 3880 4064 4074
subst 3878 3880 3725 3886 4075
* 3872 222
* 3876 536
= 4078 4065
= 536 1
+ 112 51
spec 3465 51 3466
= 1 3240
= 3240 1
+ 112 0
s 4085
= 3247 193
add0 112
law 4088
refl 4086
law 4090
subst 4087 4085 112 4089 4091
addS 112 0
law 4093
subst 4084 4086 222 4092 4094
refl 4081
law 4096
subst 4083 4081 222 4095 4097
subst 4080 4081 3873 4082 4098
refl 4077
law 4100
subst 4079 222 3873 4099 4101
* 1 536
= 3718 4103
= 3717 1
+ 64 3706
+ 4106 17
+ 3727 3731
+ 4108 1
+ 3727 3760
= 4109 4110
spec 3864 3706 3865
spec 4111 17 4112
= 3717 1759
= 3716 1
* 1 3770
* 5 25
+ 3727 59
= 4117 4118
spec 73 5 3113
spec 4119 3705 4120
= 3716 59
= 3699 1
= 3699 42
= 3573 3565
spec 66 112 653
spec 4125 17 4126
refl 416
law 4128
subst 4124 303 3705 4127 4129
subst 4123 3779 3770 3788 4130
refl 419
law 4132
subst 4122 416 3770 4131 4133
subst 4115 4116 4106 4121 4134
refl 420
law 4136
subst 4114 419 4106 4135 4137
subst 4105 4107 3872 4113 4138
refl 421
law 4140
subst 4104 420 3872 4139 4141
subst 3870 4077 3874 4102 4142
subst 3870 3874 3725 4076 4143
refl 422
law 4145
subst 3869 421 3725 4144 4146
subst 3721 3726 3715 3868 4147
subst 3720 422 3715 4148 4146
+ 3709 3770
+ 3706 4150
+ 3704 4151
+ 64 4152
+ 17 4153
+ 17 3730
+ 3734 4155
+ 3731 4156
+ 3729 4157
+ 3727 4158
+ 112 4159
= 4160 1
+ 17 4152
+ 64 4162
+ 112 4158
+ 3727 4164
= 4165 3746
= 4164 1
+ 17 4151
+ 3704 4168
+ 112 4157
+ 3729 4170
= 4171 3753
= 4170 1
+ 17 4150
+ 3706 4174
+ 112 4156
+ 3731 4176
= 4177 3760
= 4176 1
+ 3709 3771
+ 112 4155
+ 3734 4181
= 4182 3767
refl 4180
law 4184
subst 4183 3771 3711 3778 4185
+ 112 3767
+ 3734 113
= 4187 4188
spec 3775 3709 3776
spec 4189 3770 4190
subst 4179 4180 3712 4186 4191
refl 4175
law 4193
subst 4178 4174 3712 4192 4194
+ 112 3760
+ 3731 113
= 4196 4197
spec 3775 3706 3776
spec 4198 4150 4199
subst 4173 4175 3713 4195 4200
refl 4169
law 4202
subst 4172 4168 3713 4201 4203
+ 112 3753
+ 3729 113
= 4205 4206
spec 3775 3704 3776
spec 4207 4151 4208
subst 4167 4169 3714 4204 4209
refl 4163
law 4211
subst 4166 4162 3714 4210 4212
+ 112 3746
+ 3727 113
= 4214 4215
spec 3775 64 3776
spec 4216 4152 4217
subst 4161 4163 3715 4213 4218
= 3701 113
= 3700 1
* 1 112
+ 1 4222
+ 51 4223
* 4224 3770
* 5 127
+ 5 4226
+ 51 4227
* 4228 4155
= 4229 1
+ 3704 3898
+ 64 4231
+ 3770 4232
+ 3729 3900
+ 3727 4234
+ 4155 4235
= 4236 1
+ 3709 3705
+ 3706 4238
+ 3704 4239
+ 64 4240
+ 5 4241
+ 3734 3730
+ 3731 4243
+ 3729 4244
+ 3727 4245
+ 17 4246
= 4247 1
+ 5 4240
+ 64 4249
+ 17 4245
+ 3727 4251
= 4252 3746
= 4251 1
+ 5 4239
+ 3704 4255
+ 17 4244
+ 3729 4257
= 4258 3753
= 4257 1
+ 5 4238
+ 3706 4261
+ 17 4243
+ 3731 4263
= 4264 3760
+ 17 3767
+ 3734 25
= 4266 4267
spec 3318 3709 3319
spec 4268 3705 4269
refl 4262
law 4271
subst 4265 4261 4150 4270 4272
+ 17 3760
+ 3731 25
= 4274 4275
spec 3318 3706 3319
spec 4276 4238 4277
subst 4260 4262 4151 4273 4278
refl 4256
law 4280
subst 4259 4255 4151 4279 4281
+ 17 3753
+ 3729 25
= 4283 4284
spec 3318 3704 3319
spec 4285 4239 4286
subst 4254 4256 4152 4282 4287
refl 4250
law 4289
subst 4253 4249 4152 4288 4290
+ 17 3746
+ 3727 25
= 4292 4293
spec 3318 64 3319
spec 4294 4240 4295
subst 4248 4250 4153 4291 4296
+ 3705 4232
+ 5 4298
+ 3730 4235
+ 17 4300
= 4301 25
= 4300 1
+ 3705 4231
+ 64 4304
+ 3730 4234
+ 3727 4306
= 4307 3746
= 4306 1
+ 3705 3898
+ 3704 4310
+ 3730 3900
+ 3729 4312
= 4313 3753
= 4312 1
+ 3705 3709
+ 3706 4316
+ 3730 3734
+ 3731 4318
= 4319 3760
spec 3786 3709 3787
refl 4317
law 4322
subst 4320 4316 4238 4321 4323
+ 3730 3760
+ 3731 3784
= 4325 4326
+ 2887 8
+ 2887 1
+ 5 4329
= 4328 4330
all 4331
spec 34 3705 653
spec 4332 3706 4333
spec 4327 3709 4334
subst 4315 4317 4239 4324 4335
refl 4311
law 4337
subst 4314 4310 4239 4336 4338
+ 3730 3753
+ 3729 3784
= 4340 4341
spec 4332 3704 4333
spec 4342 3898 4343
subst 4309 4311 4240 4339 4344
refl 4305
law 4346
subst 4308 4304 4240 4345 4347
+ 3730 3746
+ 3727 3784
= 4349 4350
spec 4332 64 4333
spec 4351 4231 4352
subst 4303 4305 4241 4348 4353
refl 4299
law 4355
subst 4302 4298 4241 4354 4356
+ 4155 1
+ 17 3784
= 4358 4359
spec 2965 3705 2966
spec 4360 4232 4361
subst 4237 4299 4242 4357 4362
subst 4237 4242 4153 4297 4363
* 51 3770
* 4223 3770
+ 4365 4366
* 51 4155
* 4227 4155
+ 4368 4369
= 4370 1
+ 3770 4366
+ 4155 4369
= 4373 4358
= 4369 1
+ 3704 3709
+ 4106 4376
+ 3729 3734
+ 4108 4378
= 4379 1
+ 3706 4376
+ 64 4381
+ 3731 4378
+ 3727 4383
= 4384 3746
+ 3731 3753
+ 3729 3760
= 4386 4387
+ 3828 1
+ 5 4389
= 3831 4390
all 4391
spec 34 3706 653
spec 4392 3704 4393
spec 4388 3709 4394
refl 4382
law 4396
subst 4385 4381 4231 4395 4397
spec 4111 4376 4112
subst 4380 4382 4232 4398 4399
* 4222 3770
+ 4116 4401
* 5 4155
* 4226 4155
+ 4403 4404
= 4405 1
+ 4106 4401
+ 4108 4404
= 4408 4109
= 4404 1
* 4222 5
* 4222 3705
+ 4411 4412
* 4226 17
* 4226 3730
+ 4414 4415
= 4416 1
+ 3704 4412
+ 3729 4415
= 4419 3753
= 4415 1
* 112 3705
* 1 4422
* 127 3730
* 5 4424
= 4425 59
= 4424 1
* 303 112
* 3698 127
= 4429 3565
refl 4428
law 4431
subst 4430 303 3705 4127 4432
= 1 4429
* 3698 1
* 127 368
= 4435 4436
all 3587
spec 86 112 653
spec 4438 17 4439
spec 4437 112 4440
subst 4434 4428 4422 4441 4432
subst 4427 4428 3954 4433 4442
subst 4427 3954 3708 3968 4443
refl 4423
law 4445
subst 4426 4422 3708 4444 4446
* 4226 1
* 5 3573
= 4448 4449
spec 85 112 3570
spec 4450 3705 4451
subst 4421 4423 3709 4447 4452
refl 4418
law 4454
subst 4420 4412 3709 4453 4455
+ 1 4415
= 4416 4457
= 4414 1
* 1 148
* 5 146
= 4461 59
spec 4125 5 4126
refl 4460
law 4464
subst 4462 148 3703 4463 4465
spec 4450 5 4451
subst 4459 4460 3704 4466 4467
refl 4413
law 4469
subst 4458 4411 3704 4468 4470
subst 4417 4418 4376 4456 4471
* 4226 25
+ 4414 4448
= 4473 4474
* 17 319
* 4476 8
* 4476 5
* 4476 1
+ 4478 4479
= 4477 4480
all 4481
spec 74 4222 653
spec 4482 5 4483
spec 4475 3705 4484
subst 4410 4413 4376 4472 4485
refl 4407
law 4487
subst 4409 4401 4376 4486 4488
+ 1 4404
= 4405 4490
refl 4402
law 4492
subst 4491 4116 4106 4121 4493
subst 4406 4407 4377 4489 4494
* 4227 1
+ 59 4448
= 4496 4497
spec 79 4222 3139
spec 4498 3770 4499
subst 4375 4402 4377 4495 4500
subst 4375 4377 4232 4400 4501
refl 4372
law 4503
subst 4374 4366 4232 4502 4504
+ 1 4369
= 4370 4506
= 4368 1
* 51 3705
+ 3535 4509
* 51 3730
+ 2570 4511
= 4512 1
+ 5 4509
+ 17 4511
= 4515 25
spec 56 3705 653
refl 4514
law 4518
subst 4516 4509 3705 4517 4519
+ 1 4511
= 4512 4521
spec 56 5 653
refl 4510
law 4524
subst 4522 3535 5 4523 4525
subst 4513 4514 3770 4520 4526
* 51 25
+ 2570 55
= 4528 4529
* 51 8
+ 3535 55
= 4531 4532
all 4533
spec 74 51 653
spec 4534 5 4535
spec 4530 3705 4536
subst 4508 4510 3770 4527 4537
refl 4367
law 4539
subst 4507 4365 3770 4538 4540
subst 4371 4372 4233 4505 4541
* 4228 1
+ 55 4496
= 4543 4544
spec 3231 4223 3232
spec 4545 3770 4546
subst 4230 4367 4233 4542 4547
subst 4230 4233 4153 4364 4548
* 4224 416
* 4228 3699
= 4551 4543
refl 4550
law 4553
subst 4552 416 3770 4131 4554
* 1 3699
= 3700 4556
= 3697 1
+ 4223 51
+ 4227 51
= 4560 1
+ 51 4222
+ 1 4562
+ 5 216
+ 51 8
= 4564 4565
spec 34 1 653
spec 33 51 4567
spec 4566 4222 4568
+ 4222 51
+ 1 4570
+ 4226 51
+ 5 4572
= 4573 8
+ 4226 1
+ 1 4226
= 4575 4576
spec 15 4222 653
spec 4577 51 4578
refl 4571
law 4580
subst 4574 4570 4562 4579 4581
+ 4227 1
+ 5 4575
= 4583 4584
spec 22 4222 3008
spec 4585 51 4586
subst 4561 4571 4563 4582 4587
subst 4561 4563 4224 4569 4588
s 4223
= 1 4560
+ 4223 0
s 4592
+ 4227 0
s 4594
= 4595 193
add0 4223
law 4597
refl 4593
law 4599
subst 4596 4592 4223 4598 4600
addS 4223 0
law 4602
subst 4561 4593 4590 4601 4603
refl 4559
law 4605
subst 4591 4559 4590 4604 4606
= 3697 193
= 543 1
* 3873 1
* 3208 5
= 4611 1
+ 55 368
+ 3535 3929
= 4614 1
+ 1 368
+ 5 3929
= 4617 8
spec 4125 1 4126
refl 4616
law 4620
subst 4618 368 4222 4619 4621
+ 1 3929
= 4614 4623
refl 4613
law 4625
subst 4624 55 1 3632 4626
subst 4615 4616 4223 4622 4627
* 3208 1
+ 55 3573
= 4629 4630
spec 3231 112 3232
spec 4631 1 4632
subst 4612 4613 4223 4628 4633
= 543 64
refl 227
law 4636
subst 4635 222 3873 4099 4637
subst 4609 4610 4223 4634 4638
refl 415
law 4640
subst 4608 227 4223 4639 4641
subst 4558 4590 4559 4607 4642
subst 4558 4559 4224 4589 4643
refl 417
law 4645
subst 4557 415 4224 4644 4646
subst 4221 4550 4225 4555 4647
subst 4221 4225 4153 4549 4648
refl 418
law 4650
subst 4220 417 4153 4649 4651
subst 3702 4154 3715 4219 4652
subst 3702 3715 422 4149 4653
gen 4654
gen 4655
gen 4656
gen 4657
mp 427 3696 4658
intro 4659
imp 394 2379
all 4661
imp 4662 89
all 4663
imp 4664 89
imp 204 4665
all 4666
spec 4666 1 653
spec 92 1 653
mp 92 4668 4669
intro 4670
imp 226 2379
all 4672
imp 4673 89
all 4674
imp 4675 89
imp 334 4676
imp 4666 4677
all 4678
= 7 0
imp 4680 89
all 4681
imp 4682 89
imp 4683 405
all 4684
imp 4685 89
all 4686
imp 4687 89
imp 97 4688
ind 4666
* 6 112
s 4691
* 4692 1
* 242 0
s 4694
= 4693 4695
imp 4696 89
all 4697
imp 4698 89
imp 4683 4699
all 4700
spec 4686 0 653
spec 181 1 653
imp 97 186
imp 678 4704
= 727 17
imp 4706 89
all 4707
imp 4708 89
imp 108 735
imp 4709 4710
all 4711
spec 125 193 653
spec 4712 0 4713
spec 4705 1 4714
mp 4683 4715 653
spec 97 1 653
mp 97 4716 4717
mp 180 4703 4718
intro 4719
dne 4720
intro 4721
gen 4722
mp 4701 4702 4723
intro 4724
intro 4725
mp 4689 4690 4726
spec 1543 5 1544
mp 102 4728 1546
mp 334 4729 653
mp 204 653 4730
= 7 536
imp 4732 89
all 4733
imp 4734 89
* 914 17
s 4736
= 2389 4737
imp 4738 89
all 4739
imp 4740 89
imp 4735 4741
all 4742
imp 4743 89
all 4744
imp 4745 89
* 339 5
= 4747 2613
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
= 169 112
imp 4754 89
all 4755
imp 4756 89
= 113 112
imp 4758 89
all 4759
imp 4760 89
* 489 5
= 4762 2624
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 2370 4769
imp 2551 4770
imp 912 4771
imp 901 4772
imp 973 966
imp 279 4774
all 4775
* 612 5
s 2656
= 4777 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 334 4785
imp 1059 4786
imp 4776 4787
imp 962 4788
all 4789
= 216 494
imp 4791 89
all 4792
imp 4793 89
= 59 617
imp 4795 89
all 4796
imp 4797 89
imp 318 4798
imp 279 4799
all 4800
* 772 5
* 1179 1
s 4803
= 4802 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 334 4811
imp 330 4812
imp 4801 4813
imp 4794 4814
all 4815
all 4816
spec 355 112 653
spec 4817 17 4818
spec 4790 17 4819
spec 4773 5 4820
mp 314 4821 653
mp 326 4822 653
spec 92 17 653
mp 4761 4823 4824
mp 4757 4825 653
= 7 538
imp 4827 89
all 4828
imp 4829 89
* 2767 17
s 4831
= 2799 4832
imp 4833 89
all 4834
imp 4835 89
imp 4830 4836
all 4837
imp 4838 89
all 4839
imp 4840 89
= 7 828
imp 4842 89
all 4843
imp 4844 89
* 1285 1
* 1319 17
s 4847
= 4846 4848
imp 4849 89
all 4850
imp 4851 89
imp 4845 4852
all 4853
imp 4854 89
all 4855
imp 4856 89
* 127 4832
+ 4858 17
* 2767 4859
s 4860
= 2799 4861
imp 4862 89
all 4863
imp 4864 89
imp 4830 4865
all 4866
* 17 2613
+ 4868 1
spec 4855 4869 653
* 772 1
= 4871 5
imp 4872 89
all 4873
imp 4874 89
s 2877
* 2438 4876
* 112 4876
+ 4878 5
* 914 4879
s 4880
= 1 4861
* 2767 1
s 4883
* 127 4884
+ 4885 1
* 2767 4886
s 4887
* 2769 4884
= 4888 4889
* 1319 1
s 4891
* 5 4892
+ 4893 1
* 1319 4894
s 4895
* 1319 5
s 4897
* 4898 4892
= 4896 4899
all 4900
spec 366 914 653
spec 4901 112 4902
spec 4890 5 4903
refl 4881
law 4905
subst 4882 4881 4877 4904 4906
= 1 127
imp 4908 89
* 2769 4832
= 2799 4910
imp 4911 89
all 4912
imp 4913 89
* 1319 319
s 4915
= 4871 4916
imp 4917 89
all 4918
imp 4919 89
* 4916 5
= 4871 4921
imp 4922 89
all 4923
imp 4924 89
imp 4920 4925
= 2719 17
imp 4927 89
all 4928
imp 4929 89
= 2719 69
imp 4931 89
all 4932
imp 4933 89
imp 4930 4934
all 4935
* 193 487
s 4937
spec 379 4938 653
spec 4936 2438 4939
spec 4926 4876 4940
= 7 319
imp 4942 89
all 4943
imp 4944 89
= 4846 4916
imp 4946 89
all 4947
imp 4948 89
imp 2796 4949
spec 4950 1 653
spec 209 127 2321
spec 382 1 653
spec 381 127 4953
mp 4830 4954 653
mp 905 4952 4955
mp 4909 4956 653
mp 4945 4951 4957
mp 2803 4941 4958
mp 4914 653 4959
intro 4960
* 1319 112
s 4962
* 4916 4963
= 4846 4964
imp 4965 89
all 4966
imp 4967 89
subst 1779 1 127 653 1908
* 828 617
s 4970
* 4971 1
= 4972 5
imp 4973 89
all 4974
imp 4975 89
* 4876 2438
= 1 4910
* 2769 1
* 1 2769
= 4979 4980
spec 66 2438 653
spec 4981 4876 4982
refl 4877
law 4984
subst 4978 4877 4977 4983 4985
* 538 494
s 4987
* 4988 1
= 4989 4832
imp 4990 89
all 4991
imp 4992 89
= 4972 4963
imp 4994 89
all 4995
imp 4996 89
* 4963 5
= 4972 4998
imp 4999 89
all 5000
imp 5001 89
imp 4997 5002
* 1143 777
s 5004
* 5005 1
= 5006 17
imp 5007 89
all 5008
imp 5009 89
= 5006 69
imp 5011 89
all 5012
imp 5013 89
imp 5010 5014
all 5015
* 536 487
s 5017
spec 379 5018 653
spec 5016 4876 5019
spec 5003 2438 5020
* 5018 17
= 5022 4876
spec 4991 17 653
mp 5023 5024 653
intro 5025
mp 4993 5021 5026
subst 4976 4977 4877 4986 5027
subst 4968 127 1 4969 5028
mp 4914 653 5029
intro 5030
mp 4909 4961 5031
intro 5032
dne 5033
subst 4875 4877 4881 4907 5034
intro 5035
gen 5036
mp 4867 4870 5037
intro 5038
mp 4857 653 5039
intro 5040
gen 5041
mp 4750 653 5042
intro 5043
dne 5044
mp 4841 653 5045
intro 5046
gen 5047
mp 4753 4826 5048
intro 5049
dne 5050
mp 4746 653 5051
intro 5052
gen 5053
mp 4664 4731 5054
intro 5055
dne 5056
intro 5057
intro 5058
gen 5059
mp 4679 4727 5060
mp 4667 4671 5061
intro 5062
intro 5063
gen 5064
gen 5065
mp 414 4660 5066
intro 5067
+ 17 51
+ 5069 1
+ 5 51
= 5070 5071
imp 5072 89
all 5073
imp 5074 89
= 3796 18
imp 5076 89
all 5077
imp 5078 89
imp 5079 2487
all 5080
spec 166 5 653
spec 5081 1 5082
spec 164 51 5083
= 169 5071
imp 5085 89
all 5086
imp 5087 89
= 5070 168
imp 5089 89
all 5090
imp 5091 89
+ 4081 1
= 5093 222
imp 5094 89
all 5095
imp 5096 89
= 5093 5
imp 5098 89
all 5099
imp 5100 89
imp 735 5101
imp 5097 5102
+ 1 51
+ 3240 1
= 5105 17
imp 5106 89
all 5107
imp 5108 89
= 5105 5
imp 5110 89
all 5111
imp 5112 89
imp 108 5113
imp 5109 5114
all 5115
spec 125 5071 653
spec 5116 6 5117
spec 5103 5104 5118
= 5071 6
= 5069 1
imp 5121 5101
spec 110 5071 653
spec 5122 6 5123
= 1 168
= 168 1
spec 2348 51 2349
= 1 5069
+ 5 0
s 5129
+ 17 0
s 5131
= 5132 193
add0 5
law 5134
refl 5130
law 5136
subst 5133 5129 5 5135 5137
addS 5 0
law 5139
subst 5121 5130 6 5138 5140
refl 5071
law 5142
subst 5128 5071 6 5141 5143
subst 5126 5071 3227 5127 5144
refl 6
law 5146
subst 5125 6 3227 5145 5147
subst 5121 3227 6 5148 5127
mp 5120 5124 5149
mp 5092 5119 5150
= 7 5071
imp 5152 89
all 5153
imp 5154 89
= 727 168
imp 5156 89
all 5157
imp 5158 89
imp 186 735
imp 5159 5160
spec 748 193 749
spec 5161 5104 5162
mp 173 5163 653
= 193 5104
= 6 1
imp 5166 186
spec 110 193 653
spec 5167 5104 5168
= 1 5071
spec 15 1 653
spec 14 51 5171
refl 5104
law 5173
subst 5170 5104 216 5172 5174
= 5071 1
+ 1 0
s 5177
= 5130 193
add0 1
law 5180
refl 5178
law 5182
subst 5179 5177 1 5181 5183
addS 1 0
law 5185
subst 5176 5178 193 5184 5186
subst 5170 5104 193 5187 5174
subst 5166 5104 216 5172 5188
subst 5166 216 5104 5175 5189
mp 5165 5169 5190
mp 5155 5164 5191
mp 5088 5151 5192
mp 5075 5084 5193
intro 5194
gen 5195
gen 5196
mp 383 5068 5197
intro 5198
= 3573 303
imp 5200 89
all 5201
imp 5202 89
* 112 64
= 5204 69
spec 5201 64 653
* 127 3727
= 5207 1
* 368 5
* 3929 17
* 1 17
= 5210 5211
refl 5209
law 5213
subst 5212 368 17 653 5214
= 1 5210
spec 4438 1 4439
spec 3964 5 5217
subst 5216 5209 5204 5218 5214
subst 5208 5209 69 5215 5219
mp 5205 5206 5220
intro 5221
mp 5203 653 5222
intro 5223
gen 5224
mp 371 653 5225
intro 5226
dne 5227
intro 5228
gen 5229
gen 5230
gen 5231
mp 380 5199 5232
intro 5233
s 148
* 17 5235
+ 5236 5
* 112 5237
s 5238
= 5239 1
* 17 17
* 5 5241
* 1 5242
+ 5211 3727
+ 5243 5244
+ 51 5245
s 303
* 5247 5235
= 1 5248
= 5248 1
+ 51 3727
+ 51 5211
* 5251 5252
+ 51 3705
+ 51 3703
* 5254 5255
= 5256 1
+ 5243 3727
+ 5252 5258
* 5 3708
+ 5260 3705
+ 5255 5261
= 5262 1
+ 5211 5258
+ 51 5264
+ 3703 5261
+ 51 5266
= 5267 216
+ 5260 1
+ 3703 5269
+ 3703 1
+ 5260 5271
= 5270 5272
+ 3728 8
+ 3728 1
+ 5 5275
= 5274 5276
all 5277
spec 34 5211 653
spec 5278 5243 5279
spec 5273 3727 5280
refl 5265
law 5282
subst 5268 5264 5245 5281 5283
+ 5255 1
+ 51 5271
= 5285 5286
+ 3227 1
= 5288 4565
all 5289
spec 23 51 653
spec 5290 5211 5291
spec 5287 5258 5292
subst 5263 5265 5246 5284 5293
* 51 5252
* 3727 5252
+ 5295 5296
* 51 5255
* 3705 5255
+ 5298 5299
= 5300 1
+ 5252 5296
+ 5255 5299
= 5303 5285
= 5299 1
+ 3727 5243
+ 3705 1
+ 1 3705
= 5307 5308
spec 15 3727 653
spec 5309 5243 5310
* 3727 5211
+ 4026 5312
* 3705 51
* 3705 3703
+ 5314 5315
= 5316 1
+ 3727 5312
+ 3705 5315
= 5319 5307
= 5315 1
* 1 5241
* 5 5322
* 5 3707
* 17 5324
= 5325 1
* 64 5241
spec 4035 5241 4036
* 59 5241
* 69 3707
* 1 3707
= 5330 5331
= 70 5211
spec 66 5 653
spec 5333 1 5334
refl 5329
law 5336
subst 5332 59 64 5335 5337
= 1 5330
* 148 1
* 112 59
= 5340 5341
all 5342
spec 86 5 653
spec 5343 1 5344
spec 84 5241 5345
subst 5339 5329 5323 5346 5337
subst 5326 5329 5327 5338 5347
subst 5326 5327 5243 5328 5348
* 17 5211
* 5 5350
* 112 3703
* 17 5352
= 5353 70
= 5352 1
* 5211 17
* 3703 1
* 5 368
= 5357 5358
spec 85 17 3570
spec 5359 17 5360
* 70 17
* 148 112
= 5363 4222
= 368 4222
spec 66 17 653
spec 5365 1 5366
refl 5362
law 5368
subst 5364 70 5211 5367 5369
= 1 5363
spec 3965 1 3966
spec 5342 17 5372
subst 5371 5362 5350 5373 5369
subst 5355 5362 5356 5370 5374
subst 5355 5356 5322 5361 5375
refl 5351
law 5377
subst 5354 5350 5322 5376 5378
* 17 368
= 4053 5380
spec 5343 17 5344
spec 5381 5211 5382
subst 5321 5351 5323 5379 5383
subst 5321 5323 5243 5349 5384
refl 5318
law 5386
subst 5320 5312 5243 5385 5387
+ 1 5315
= 5316 5389
spec 53 3727 653
refl 5313
law 5392
subst 5390 4026 3727 5391 5393
subst 5317 5318 5306 5388 5394
* 3705 216
+ 5314 4053
= 5396 5397
* 3730 8
* 3730 5
+ 5400 3959
= 5399 5401
all 5402
spec 74 3727 653
spec 5403 51 5404
spec 5398 5211 5405
subst 5305 5313 5306 5395 5406
subst 5305 5306 5258 5311 5407
refl 5302
law 5409
subst 5304 5296 5258 5408 5410
+ 1 5299
= 5300 5412
= 5298 1
* 51 51
* 51 5211
+ 5415 5416
* 51 3703
+ 5415 5418
= 5419 1
+ 51 5416
+ 51 5418
= 5422 216
spec 56 5211 653
refl 5421
law 5425
subst 5423 5416 5211 5424 5426
+ 1 5418
= 5419 5428
spec 56 51 653
refl 5417
law 5431
subst 5429 5415 51 5430 5432
subst 5420 5421 5252 5427 5433
* 51 216
+ 5415 55
= 5435 5436
spec 4534 51 4535
spec 5437 5211 5438
subst 5414 5417 5252 5434 5439
refl 5297
law 5441
subst 5413 5295 5252 5440 5442
subst 5301 5302 5259 5411 5443
* 5254 1
+ 55 4053
= 5445 5446
spec 3231 3727 3232
spec 5447 5252 5448
subst 5257 5297 5259 5444 5449
subst 5257 5259 5246 5294 5450
* 5251 357
* 5254 5235
= 5453 5445
= 5235 1
+ 5211 51
+ 1 3703
= 5271 5457
spec 15 5211 653
spec 5458 51 5459
s 5211
+ 3703 51
= 1 5462
= 5462 1
+ 5211 0
s 5465
+ 3703 0
s 5467
= 5468 193
add0 5211
law 5470
refl 5466
law 5472
subst 5469 5465 5211 5471 5473
addS 5211 0
law 5475
subst 5464 5466 5461 5474 5476
refl 5456
law 5478
subst 5463 5456 5461 5477 5479
= 5235 193
refl 357
law 5482
subst 5481 70 5211 5367 5483
subst 5455 5461 5456 5480 5484
subst 5455 5456 5252 5460 5485
refl 5452
law 5487
subst 5454 357 5252 5486 5488
* 1 5235
= 5248 5490
= 5247 1
+ 3727 51
spec 5309 51 5310
s 3727
+ 3705 51
= 1 5496
= 5496 1
+ 3727 0
s 5499
+ 3705 0
s 5501
= 5502 193
add0 3727
law 5504
refl 5500
law 5506
subst 5503 5499 3727 5505 5507
addS 3727 0
law 5509
subst 5498 5500 5495 5508 5510
refl 5493
law 5512
subst 5497 5493 5495 5511 5513
= 5247 193
spec 5365 5 5366
refl 362
law 5517
subst 5515 69 3727 5516 5518
subst 5492 5495 5493 5514 5519
subst 5492 5493 5251 5494 5520
refl 363
law 5522
subst 5491 362 5251 5521 5523
subst 5250 5452 5253 5489 5524
subst 5250 5253 5246 5451 5525
subst 5249 363 5246 5526 5523
+ 5245 51
+ 3703 3705
+ 5260 5529
+ 5530 51
= 5531 1
+ 51 5244
+ 5243 5533
+ 5260 216
+ 51 5269
= 5535 5536
* 17 3733
+ 5538 8
+ 5538 1
+ 5 5540
= 5539 5541
all 5542
spec 34 5243 653
spec 5543 51 5544
spec 5537 5244 5545
+ 5244 51
+ 5243 5547
+ 5529 51
+ 5260 5549
= 5550 5269
= 5549 1
+ 5211 5251
+ 3703 216
= 5554 5286
spec 5278 51 5279
spec 5555 3727 5556
+ 5211 5493
+ 3703 5496
= 5559 5271
refl 5558
law 5561
subst 5560 5493 5251 5494 5562
+ 5529 1
+ 3703 5307
= 5564 5565
+ 3728 5
+ 5567 1
= 5568 5274
all 5569
spec 23 5211 653
spec 5570 3727 5571
spec 5566 51 5572
subst 5552 5558 5553 5563 5573
subst 5552 5553 5533 5557 5574
refl 5548
law 5576
subst 5551 5547 5533 5575 5577
+ 5530 1
+ 5260 5564
= 5579 5580
+ 5538 5
+ 5582 1
= 5583 5539
all 5584
spec 23 5243 653
spec 5585 5244 5586
spec 5581 51 5587
subst 5532 5548 5534 5578 5588
subst 5532 5534 5246 5546 5589
s 5245
= 1 5531
+ 5245 0
s 5593
+ 5530 0
s 5595
= 5596 193
add0 5245
law 5598
refl 5594
law 5600
subst 5597 5593 5245 5599 5601
addS 5245 0
law 5603
subst 5532 5594 5591 5602 5604
refl 5528
law 5606
subst 5592 5528 5591 5605 5607
= 5239 193
= 5238 1
* 1 3727
+ 5611 5
+ 1 5612
* 17 5613
* 5 3705
+ 5615 17
+ 5 5616
* 112 5617
= 5618 1
* 17 5612
+ 70 5620
* 112 5616
+ 148 5622
= 5623 1
+ 5211 5620
+ 3703 5622
= 5626 5271
= 5622 1
* 17 5611
+ 5629 69
* 112 5615
+ 5631 303
= 5632 1
+ 5243 69
+ 5260 303
= 5635 5269
refl 5634
law 5637
subst 5636 69 3727 5516 5638
+ 1 303
= 5632 5640
= 5631 1
* 17 3727
* 1 5643
* 5 4422
= 5645 59
= 4422 1
* 3727 17
spec 5381 17 5382
* 69 17
= 4428 4222
refl 5650
law 5652
subst 5651 69 3727 5516 5653
= 1 4428
* 303 1
* 112 70
= 5656 5657
spec 3965 5 3966
spec 5658 17 5659
subst 5655 5650 5643 5660 5653
subst 5647 5650 5648 5654 5661
subst 5647 5648 5242 5649 5662
refl 5644
law 5664
subst 5646 5643 5242 5663 5665
* 5211 3727
spec 5359 3727 5360
* 70 3727
* 148 3705
= 5670 3706
refl 5669
law 5672
subst 5671 70 5211 5367 5673
= 1 5670
spec 5342 3727 5372
subst 5675 5669 5629 5676 5673
subst 5642 5669 5667 5674 5677
subst 5642 5667 5644 5668 5678
subst 5642 5644 5243 5666 5679
refl 5630
law 5681
subst 5641 5629 5243 5680 5682
subst 5633 5634 5258 5639 5683
+ 5615 1
* 112 5685
+ 5631 368
= 5686 5687
spec 3932 5611 3933
spec 5688 5 5689
subst 5628 5630 5258 5684 5690
refl 5625
law 5692
subst 5627 5620 5258 5691 5693
+ 1 5622
= 5623 5695
refl 5621
law 5697
subst 5696 70 5211 5367 5698
subst 5624 5625 5264 5694 5699
spec 3932 1 3933
spec 3075 5612 5701
subst 5619 5621 5264 5700 5702
subst 5619 5264 5245 5281 5703
= 5238 368
= 5237 1
+ 5612 1
+ 5616 5
= 5708 1
+ 5611 13
+ 5615 8
+ 5 5685
= 5711 5712
* 17 3730
+ 5714 8
+ 5714 1
+ 5 5716
= 5715 5717
all 5718
spec 34 5611 653
spec 5719 1 5720
spec 5713 5 5721
+ 5611 8
+ 5615 18
= 5724 5685
refl 5723
law 5726
subst 5725 8 13 3276 5727
+ 5616 1
+ 5615 25
= 5729 5730
+ 5714 5
+ 5732 1
= 5733 5715
all 5734
spec 23 5611 653
spec 5735 5 5736
spec 5731 1 5737
subst 5709 5723 5710 5728 5738
subst 5709 5710 5613 5722 5739
= 5237 13
= 5236 1
* 5 5252
* 17 5255
= 5744 1
+ 5 5611
spec 2348 5611 2349
* 5 5211
+ 3059 5748
* 17 3703
+ 3062 5750
= 5751 1
+ 5 5748
+ 17 5750
= 5754 25
= 5750 1
* 64 17
spec 4035 17 4036
* 59 17
* 69 112
= 5760 4222
refl 5759
law 5762
subst 5761 59 64 5335 5763
= 1 5760
spec 84 17 5345
subst 5765 5759 5748 5766 5763
subst 5756 5759 5757 5764 5767
subst 5756 5757 5611 5758 5768
refl 5753
law 5770
subst 5755 5748 5611 5769 5771
+ 1 5750
= 5751 5773
refl 5749
law 5775
subst 5774 3059 5 3085 5776
subst 5752 5753 5746 5772 5777
spec 3092 5211 3093
subst 5745 5749 5746 5778 5779
subst 5745 5746 5612 5747 5780
= 5236 70
refl 358
law 5783
subst 5782 357 5252 5486 5784
subst 5742 5743 5612 5781 5785
refl 359
law 5787
subst 5741 358 5612 5786 5788
subst 5706 5707 5613 5740 5789
refl 360
law 5791
subst 5705 359 5613 5790 5792
subst 5610 5614 5245 5704 5793
refl 361
law 5795
subst 5609 360 5245 5794 5796
subst 5240 5591 5528 5608 5797
subst 5240 5528 5246 5590 5798
subst 5240 5246 363 5527 5799
gen 5800
gen 5801
gen 5802
mp 367 5234 5803
intro 5804
* 795 5
* 5018 1
s 5807
= 5806 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
= 58 319
imp 5816 89
all 5817
spec 911 193 653
spec 220 1 653
mp 220 5819 5820
= 113 127
imp 5822 89
all 5823
imp 5824 89
imp 2491 186
imp 610 5826
spec 4712 17 4713
spec 5827 112 5828
+ 193 5
= 5830 17
spec 392 5 653
+ 6 17
= 5833 1
+ 51 13
+ 168 5
= 1 5836
= 5836 1
+ 51 17
+ 5839 5
= 5840 1
+ 51 18
= 5842 216
refl 4565
law 5844
subst 5843 8 13 3276 5845
+ 5839 1
+ 51 25
= 5847 5848
spec 5290 5 5291
spec 5849 1 5850
subst 5841 4565 5835 5846 5851
= 5836 13
refl 7
law 5854
subst 5853 6 3227 5145 5855
subst 5838 5288 5835 5852 5856
subst 5837 7 5835 5857 5855
+ 216 5
spec 5290 1 5291
spec 5289 5 5860
= 5833 42
refl 5830
law 5863
subst 5862 193 216 5189 5864
subst 5834 5859 5835 5861 5865
subst 5834 5835 7 5858 5866
subst 5834 7 17 653 5867
mp 5831 5832 5868
intro 5869
mp 394 5829 5870
mp 5825 5871 653
mp 2370 5821 5872
* 1096 5
s 4989
= 5874 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
* 795 1
* 794 794
* 794 5884
s 5885
= 5883 5886
imp 5887 89
all 5888
= 216 794
imp 5890 89
all 5891
imp 5892 89
spec 289 335 653
= 216 543
imp 5895 89
all 5896
imp 5897 89
imp 279 5898
imp 2559 5899
spec 301 168 653
spec 5900 319 5901
mp 2555 5902 2591
mp 962 5903 653
mp 5893 5894 5904
* 538 617
s 5906
* 5907 5
s 4972
= 5908 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
* 536 17
* 536 1095
* 5917 5918
+ 5919 5
* 1096 5920
= 5921 5875
imp 5922 89
all 5923
imp 5924 89
* 222 5
* 222 794
* 5926 5927
+ 5928 1
spec 5914 5929 653
* 795 5929
* 5018 5928
s 5932
= 5931 5933
spec 5923 5928 653
= 5921 1
* 795 5928
+ 5937 5883
* 1096 5919
+ 5939 5874
= 5940 1
+ 5937 5886
* 1095 1095
* 1095 5943
s 5944
+ 5939 5945
= 5946 1
* 488 5928
s 5948
+ 5937 5949
* 974 5919
s 5951
+ 5939 5952
= 5953 1
+ 795 488
* 5955 5928
s 5956
+ 1096 974
* 5958 5919
s 5959
* 1 5919
s 5961
= 5960 5962
= 1 4988
= 4988 1
+ 222 168
* 5966 487
s 5967
+ 536 222
* 5969 494
s 5970
= 5971 1
+ 794 488
s 5973
= 1 5958
+ 1096 1
+ 1095 1
s 5977
= 5976 5978
spec 11 794 653
spec 5979 488 5980
refl 5955
law 5982
subst 5975 5955 5974 5981 5983
= 5971 193
* 5969 1
+ 546 227
= 5986 5987
+ 538 5
* 5989 1
+ 1775 59
= 5990 5991
all 5992
spec 80 222 653
spec 5993 168 5994
spec 5988 487 5995
refl 5968
law 5997
subst 5985 5967 5973 5996 5998
subst 5972 5974 5955 5984 5999
* 1 494
s 6001
= 4988 6002
+ 222 17
s 6004
= 1 5969
addS 222 17
law 6007
refl 5966
law 6009
subst 6006 5966 6005 6008 6010
= 538 193
+ 536 112
= 1 6013
refl 6004
law 6015
subst 6014 6004 127 653 6016
refl 536
law 6018
subst 6012 127 6004 6017 6019
subst 3239 6005 5966 6011 6020
refl 5018
law 6022
subst 6003 536 5966 6021 6023
subst 5965 5968 5955 6000 6024
subst 5964 5018 5955 6025 6023
refl 5957
law 6027
subst 5963 5955 5018 6026 6028
+ 5937 5948
s 6030
+ 5939 5951
s 6032
= 6033 193
= 1 5959
* 5958 1
* 1096 1
* 974 1
+ 6037 6038
= 6036 6039
+ 5907 5
* 6041 1
* 5907 1
+ 6043 59
= 6042 6044
all 6045
spec 80 795 653
spec 6046 488 6047
spec 6040 5928 6048
refl 5956
law 6050
subst 6035 5956 6030 6049 6051
refl 6031
law 6053
subst 6034 6030 5956 6052 6054
addS 5937 5948
law 6056
subst 5954 6031 5957 6055 6057
subst 5954 5957 5933 6029 6058
+ 5939 193
= 5946 6060
= 1 5951
= 5951 1
* 168 5926
* 487 5927
* 6064 6065
* 494 5918
* 1 6067
= 6068 5944
* 222 5917
= 1 6070
= 6070 1
* 168 5
* 222 6073
* 222 17
* 536 6075
= 6076 546
refl 6074
law 6078
subst 6077 6073 487 653 6079
+ 5615 3703
+ 3727 6081
+ 5 6082
= 1 6076
= 6076 1
+ 5 3727
* 3873 6086
* 3208 3710
= 6088 1
+ 6086 6081
+ 3710 1
+ 17 5307
= 6091 6092
spec 2965 3727 2966
spec 6093 6081 6094
* 51 6086
* 112 6086
+ 6096 6097
* 51 3710
* 127 3710
+ 6099 6100
= 6101 1
+ 6086 6097
+ 3710 6100
= 6104 6091
= 6100 1
+ 3703 5615
+ 1 3728
= 5275 6108
spec 15 3703 653
spec 6109 5615 6110
* 112 3727
+ 148 6112
* 127 3705
+ 146 6114
= 6115 1
+ 3703 6112
+ 3728 6114
= 6118 5275
= 6114 1
* 5 303
* 17 3698
= 6122 70
refl 6121
law 6124
subst 6123 303 3705 4127 6125
* 3703 17
* 3728 1
* 17 3573
= 6128 6129
spec 5343 112 5344
spec 6130 17 6131
* 148 17
* 146 112
= 6134 4222
refl 6133
law 6136
subst 6135 148 3703 4463 6137
= 1 6134
* 146 1
* 127 70
= 6140 6141
spec 4438 5 4439
spec 6142 17 6143
subst 6139 6133 6112 6144 6137
subst 6120 6133 6127 6138 6145
subst 6120 6127 6121 6132 6146
subst 6120 6121 5615 6126 6147
refl 6117
law 6149
subst 6119 6112 5615 6148 6150
+ 1 6114
= 6115 6152
refl 6113
law 6154
subst 6153 148 3703 4463 6155
subst 6116 6117 6107 6151 6156
* 127 25
+ 146 3573
= 6158 6159
* 319 8
+ 3575 3224
= 6161 6162
all 6163
spec 74 112 653
spec 6164 5 6165
spec 6160 3727 6166
subst 6106 6113 6107 6157 6167
subst 6106 6107 6081 6111 6168
refl 6103
law 6170
subst 6105 6097 6081 6169 6171
+ 1 6100
= 6101 6173
= 6099 1
* 51 3727
+ 3535 6176
+ 2570 4509
= 6178 1
+ 5 6176
+ 17 4509
= 6181 25
spec 56 3727 653
refl 6180
law 6184
subst 6182 6176 3727 6183 6185
+ 1 4509
= 6178 6187
refl 6177
law 6189
subst 6188 3535 5 4523 6190
subst 6179 6180 6086 6186 6191
spec 4530 3727 4536
subst 6175 6177 6086 6192 6193
refl 6098
law 6195
subst 6174 6096 6086 6194 6196
subst 6102 6103 6090 6172 6197
spec 4631 6086 4632
subst 6089 6098 6090 6198 6199
subst 6089 6090 6083 6095 6200
* 3873 6073
* 3208 6075
= 6203 4629
= 6075 1
* 5839 5
* 3873 17
= 6207 1
+ 3535 69
+ 2570 303
= 6210 1
+ 5 69
+ 17 303
= 6213 25
refl 6212
law 6215
subst 6214 69 3727 5516 6216
= 6210 5640
refl 6209
law 6219
subst 6218 3535 5 4523 6220
subst 6211 6212 6086 6217 6221
= 4610 4613
spec 3231 17 3232
spec 6223 5 6224
subst 6208 6209 6086 6222 6225
= 6075 5211
= 222 1
= 113 1759
spec 15 17 653
spec 6229 51 6230
= 1 4081
= 4081 1
= 4086 193
add0 17
law 6235
refl 5132
law 6237
subst 6234 5131 17 6236 6238
addS 17 0
law 6240
subst 6233 5132 168 6239 6241
refl 5069
law 6243
subst 6232 5069 168 6242 6244
subst 6228 5069 5839 6231 6245
refl 6073
law 6247
subst 6227 168 5839 6246 6248
subst 6205 6206 6086 6226 6249
refl 6202
law 6251
subst 6204 6073 6086 6250 6252
* 1 6075
= 6076 6254
subst 6255 222 3873 4099 6079
subst 6085 6202 6087 6253 6256
subst 6085 6087 6083 6201 6257
subst 6084 6074 6083 6258 6079
+ 5 3703
* 5839 6260
+ 17 3728
* 3873 6262
= 6263 1
+ 3727 5615
+ 6260 6265
+ 3705 5714
+ 6262 6267
= 6268 1
+ 3703 6265
+ 5 6270
+ 3728 6267
+ 17 6272
= 6273 25
= 6272 1
+ 3727 6107
+ 3728 5714
+ 3705 6277
= 6278 5307
refl 6276
law 6280
subst 6279 6107 6081 6111 6281
+ 3728 5307
+ 3705 5275
= 6283 6284
+ 3844 8
+ 3844 1
+ 5 6287
= 6286 6288
all 6289
spec 34 3703 653
spec 6290 3727 6291
spec 6285 5615 6292
subst 6275 6276 6082 6282 6293
refl 6271
law 6295
subst 6274 6270 6082 6294 6296
+ 6262 1
+ 17 5275
= 6298 6299
spec 2965 3703 2966
spec 6300 6265 6301
subst 6269 6271 6083 6297 6302
* 51 6260
* 17 6260
+ 6304 6305
* 51 6262
* 112 6262
+ 6307 6308
= 6309 1
+ 6260 6305
+ 6262 6308
= 6312 6298
= 6308 1
+ 69 5750
* 112 3728
+ 303 6316
= 6317 1
+ 3727 5750
+ 3705 6316
= 6320 5307
= 6316 1
* 3727 112
spec 5381 112 5382
* 303 127
= 6325 3565
refl 5760
law 6327
subst 6326 69 3727 5516 6328
= 1 6325
spec 5658 112 5659
subst 6330 5760 5750 6331 6328
subst 6322 5760 6323 6329 6332
subst 6322 6323 5615 6324 6333
refl 6319
law 6335
subst 6321 5750 5615 6334 6336
+ 1 6316
= 6317 6338
refl 6315
law 6340
subst 6339 69 3727 5516 6341
subst 6318 6319 6265 6337 6342
* 112 25
+ 303 368
= 6344 6345
spec 3932 5 3933
spec 6346 3703 6347
subst 6314 6315 6265 6343 6348
refl 6311
law 6350
subst 6313 6305 6265 6349 6351
+ 1 6308
= 6309 6353
= 6307 1
+ 3535 5418
* 51 3728
+ 2570 6357
= 6358 1
+ 5 5418
+ 17 6357
= 6361 25
spec 56 3703 653
refl 6360
law 6364
subst 6362 5418 3703 6363 6365
+ 1 6357
= 6358 6367
refl 6356
law 6369
subst 6368 3535 5 4523 6370
subst 6359 6360 6260 6366 6371
spec 4530 3703 4536
subst 6355 6356 6260 6372 6373
refl 6306
law 6375
subst 6354 6304 6260 6374 6376
subst 6310 6311 6266 6352 6377
spec 6223 6260 6224
subst 6264 6306 6266 6378 6379
subst 6264 6266 6083 6303 6380
* 5839 5926
* 3873 5917
= 6383 4610
= 5917 1
* 3873 5
* 3208 17
= 6387 1
+ 3535 148
+ 2570 146
= 6390 1
+ 5 148
+ 17 146
= 6393 25
refl 6392
law 6395
subst 6394 148 3703 4463 6396
+ 1 146
= 6390 6398
refl 6389
law 6400
subst 6399 3535 5 4523 6401
subst 6391 6392 6260 6397 6402
spec 4631 5 4632
subst 6388 6389 6260 6403 6404
= 5917 5211
refl 5926
law 6407
subst 6406 222 3873 4099 6408
subst 6385 6386 6260 6405 6409
refl 6382
law 6411
subst 6384 5926 6260 6410 6412
* 1 5917
= 6070 6414
refl 6064
law 6416
subst 6415 168 5839 6246 6417
subst 6072 6382 6261 6413 6418
subst 6072 6261 6083 6381 6419
subst 6072 6083 6074 6259 6420
subst 6072 6074 794 6080 6421
subst 6071 6064 794 6422 6417
* 1095 1
= 6424 5944
= 1 6067
= 6067 1
* 487 222
* 6428 794
* 494 536
* 6430 1095
* 1 1095
= 6431 6432
* 494 1
= 6434 6001
spec 66 487 653
spec 6435 222 6436
refl 6429
law 6438
subst 6433 6428 794 6437 6439
= 1 6431
* 6430 1
* 494 546
= 6442 6443
* 617 5
* 6445 1
* 617 59
= 6446 6447
all 6448
spec 86 487 653
spec 6449 222 6450
spec 6444 794 6451
subst 6441 6429 6065 6452 6439
subst 6427 6429 5884 6440 6453
refl 6065
law 6455
subst 6426 6065 5884 6454 6456
refl 5885
law 6458
subst 6425 5884 6065 6457 6459
subst 6069 794 6064 6423 6460
* 5917 1
* 974 6462
* 6070 6434
= 6463 6464
* 2673 59
* 617 1
* 543 6467
= 6466 6468
all 6469
* 1771 59
* 1792 70
= 6471 6472
all 6473
all 6474
spec 309 168 653
spec 6475 487 6476
spec 6470 5926 6477
spec 6465 5927 6478
subst 6063 6066 5885 6461 6479
refl 5948
law 6481
subst 6062 5948 5885 6480 6482
refl 5942
law 6484
subst 6061 5885 5948 6483 6485
subst 5947 5950 5933 6059 6486
+ 5939 1
= 5940 6488
refl 5938
law 6490
subst 6489 5883 5886 653 6491
subst 5941 5942 5933 6487 6492
+ 5919 1
* 1096 6494
+ 5939 6037
= 6495 6496
* 5907 8
+ 5908 6043
= 6498 6499
all 6500
spec 74 795 653
spec 6501 5928 6502
spec 6497 1 6503
subst 5936 5938 5933 6493 6504
mp 5934 5935 6505
intro 6506
mp 5925 5930 6507
intro 6508
mp 5916 653 6509
intro 6510
gen 6511
mp 5889 5905 6512
intro 6513
dne 6514
mp 5882 653 6515
intro 6516
gen 6517
mp 5818 5873 6518
intro 6519
dne 6520
mp 5815 653 6521
intro 6522
gen 6523
mp 333 653 6524
intro 6525
dne 6526
intro 6527
intro 6528
intro 6529
intro 6530
gen 6531
gen 6532
gen 6533
gen 6534
mp 356 5805 6535
intro 6536
* 3698 69
= 6538 1
* 112 83
* 112 69
* 127 6541
= 6542 1
* 112 4034
* 146 148
= 1 6545
spec 6142 70 6143
refl 305
law 6548
subst 6546 305 6544 6547 6549
= 6542 3573
= 6541 1
* 17 148
= 1 6553
= 6553 1
= 6553 70
refl 4034
law 6557
subst 6556 70 5211 5367 6558
subst 6555 5748 5611 5769 6559
subst 6554 4034 5611 6560 6558
* 17 64
= 6112 1
* 1 69
= 6121 59
refl 6564
law 6566
subst 6565 69 3727 5516 6567
* 5211 5
spec 5359 5 5360
* 70 5
= 6133 5211
refl 6571
law 6573
subst 6572 70 5211 5367 6574
= 1 6133
spec 5342 5 5372
subst 6576 6571 6562 6577 6574
subst 6563 6571 6569 6575 6578
subst 6563 6569 6564 6570 6579
subst 6563 6564 5611 6568 6580
= 6541 368
refl 83
law 6583
subst 6582 59 64 5335 6584
subst 6552 6562 5611 6581 6585
subst 6552 5611 4034 6561 6586
refl 6540
law 6588
subst 6551 83 4034 6587 6589
subst 6543 6544 305 6550 6590
spec 4437 59 4440
subst 6539 6540 305 6591 6592
gen 6593
gen 6594
gen 6595
gen 6596
mp 310 6537 6597
intro 6598
+ 5415 1
= 6600 69
imp 6601 89
all 6602
imp 6603 89
= 216 5415
imp 6605 89
all 6606
imp 6607 89
= 6600 5
imp 6609 89
all 6610
imp 6611 89
imp 6612 279
imp 6608 6613
imp 108 279
imp 294 6615
all 6616
spec 125 51 653
spec 6617 5415 6618
spec 6614 59 6619
= 51 5415
= 51 1
imp 6622 279
spec 110 51 653
spec 6623 5415 6624
= 1 5415
refl 5415
law 6627
subst 6626 5415 51 5430 6628
mp 6621 6625 6629
mp 6608 6620 6630
= 6600 148
imp 6632 89
all 6633
imp 6634 89
imp 279 6635
imp 464 6636
= 2571 3929
imp 6638 89
all 6639
imp 6640 89
imp 108 6641
imp 314 6642
all 6643
spec 2586 5 2587
spec 6644 51 6645
spec 6637 1 6646
mp 294 6647 653
mp 279 6648 653
mp 6604 6631 6649
intro 6650
intro 6651
gen 6652
gen 6653
mp 302 6599 6654
intro 6655
spec 280 1 653
mp 279 6657 653
* 168 1
* 17 5241
s 6660
= 6659 6661
imp 6662 89
all 6663
imp 6664 89
s 59
* 6 6666
= 6667 284
spec 6663 6666 653
s 64
* 193 6670
* 1 1
* 1 6672
s 6673
= 6671 6674
subst 1299 5 193 653 1301
s 6
* 6 5
s 6678
* 6677 6679
= 6680 1
+ 6672 6673
+ 6672 6682
+ 6672 6683
+ 1 6684
+ 1 6685
+ 1 6686
+ 51 6687
+ 51 6688
* 193 193
* 193 6690
s 6691
* 6 6
* 6 6693
s 6694
= 1 6695
= 6695 1
+ 6688 51
+ 282 283
+ 282 6699
+ 282 6700
+ 5 6701
+ 5 6702
+ 5 6703
+ 51 6704
+ 6705 51
= 6706 1
+ 6687 51
+ 51 6708
+ 6704 51
+ 51 6710
= 6711 216
= 6710 1
+ 51 6686
+ 1 6714
spec 4566 6686 4568
+ 6686 51
+ 1 6717
+ 6703 51
+ 5 6719
= 6720 8
= 6719 1
+ 51 6685
+ 1 6723
spec 4566 6685 4568
+ 6685 51
+ 1 6726
+ 6702 51
+ 5 6728
= 6729 8
= 6728 1
+ 51 6684
+ 1 6732
spec 4566 6684 4568
+ 6684 51
+ 1 6735
+ 6701 51
+ 5 6737
= 6738 8
= 6737 1
+ 51 6683
+ 6672 6741
+ 282 216
+ 282 1
+ 51 6744
= 6743 6745
+ 5241 8
+ 5241 1
+ 5 6748
= 6747 6749
all 6750
spec 34 6672 653
spec 6751 51 6752
spec 6746 6683 6753
+ 6683 51
+ 6672 6755
+ 6700 51
+ 282 6757
= 6758 6744
= 6757 1
+ 51 6682
+ 6672 6761
spec 6746 6682 6753
+ 6682 51
+ 6672 6764
+ 6699 51
+ 282 6766
= 6767 6744
= 6766 1
+ 51 6673
+ 6672 6770
spec 6746 6673 6753
+ 6673 51
+ 6672 6773
+ 283 51
+ 282 6775
= 6776 6744
+ 283 1
+ 1 283
= 6778 6779
spec 15 6673 653
spec 6780 51 6781
refl 6774
law 6783
subst 6777 6773 6770 6782 6784
+ 6699 1
+ 282 6778
= 6786 6787
+ 5241 5
+ 6789 1
= 6790 6747
all 6791
spec 23 6672 653
spec 6792 6673 6793
spec 6788 51 6794
subst 6769 6774 6771 6785 6795
subst 6769 6771 6761 6772 6796
refl 6765
law 6798
subst 6768 6764 6761 6797 6799
+ 6700 1
+ 282 6786
= 6801 6802
spec 6792 6682 6793
spec 6803 51 6804
subst 6760 6765 6762 6800 6805
subst 6760 6762 6741 6763 6806
refl 6756
law 6808
subst 6759 6755 6741 6807 6809
+ 6701 1
+ 282 6801
= 6811 6812
spec 6792 6683 6793
spec 6813 51 6814
subst 6740 6756 6742 6810 6815
subst 6740 6742 6732 6754 6816
refl 6736
law 6818
subst 6739 6735 6732 6817 6819
+ 6702 1
+ 5 6811
= 6821 6822
spec 22 6684 3008
spec 6823 51 6824
subst 6731 6736 6733 6820 6825
subst 6731 6733 6723 6734 6826
refl 6727
law 6828
subst 6730 6726 6723 6827 6829
+ 6703 1
+ 5 6821
= 6831 6832
spec 22 6685 3008
spec 6833 51 6834
subst 6722 6727 6724 6830 6835
subst 6722 6724 6714 6725 6836
refl 6718
law 6838
subst 6721 6717 6714 6837 6839
+ 6704 1
+ 5 6831
= 6841 6842
spec 22 6686 3008
spec 6843 51 6844
subst 6713 6718 6715 6840 6845
subst 6713 6715 6688 6716 6846
refl 6709
law 6848
subst 6712 6708 6688 6847 6849
+ 6705 1
+ 51 6841
= 6851 6852
spec 5290 6687 5291
spec 6853 51 6854
subst 6707 6709 6689 6850 6855
s 6688
= 1 6706
+ 6688 0
s 6859
+ 6705 0
s 6861
= 6862 193
add0 6688
law 6864
refl 6860
law 6866
subst 6863 6859 6688 6865 6867
addS 6688 0
law 6869
subst 6707 6860 6857 6868 6870
refl 6698
law 6872
subst 6858 6698 6857 6871 6873
= 6695 193
= 6694 1
+ 1 6672
+ 1 6877
+ 51 6878
* 216 6879
+ 5 282
+ 5 6881
+ 51 6882
* 3227 6883
= 6884 1
+ 1 6683
+ 6879 6886
+ 5 6700
+ 6883 6888
= 6889 1
+ 6878 6886
+ 51 6891
+ 6882 6888
+ 51 6893
= 6894 216
= 6893 1
+ 6877 6886
+ 1 6897
+ 6881 6888
+ 5 6899
= 6900 8
= 6899 1
+ 6672 6886
+ 1 6903
+ 282 6888
+ 5 6905
= 6906 8
+ 282 8
+ 5 6744
= 6908 6909
spec 6751 1 6752
spec 6910 6683 6911
refl 6904
law 6913
subst 6907 6903 6685 6912 6914
+ 6881 1
= 6916 6909
spec 22 6672 3008
spec 6917 6886 6918
subst 6902 6904 6686 6915 6919
refl 6898
law 6921
subst 6901 6897 6686 6920 6922
+ 6882 1
+ 5 6916
= 6924 6925
spec 22 6877 3008
spec 6926 6886 6927
subst 6896 6898 6687 6923 6928
refl 6892
law 6930
subst 6895 6891 6687 6929 6931
+ 6883 1
+ 51 6924
= 6933 6934
spec 5290 6878 5291
spec 6935 6886 6936
subst 6890 6892 6688 6932 6937
* 51 6879
* 1 6879
+ 6939 6940
* 51 6883
* 5 6883
+ 6942 6943
= 6944 1
+ 6879 6940
+ 6883 6943
= 6947 6933
= 6943 1
* 1 6878
+ 52 6950
* 5 6882
+ 3059 6952
= 6953 1
+ 1 6950
+ 5 6952
= 6956 8
= 6952 1
* 1 6877
+ 6672 6959
* 5 6881
+ 282 6961
= 6962 6744
* 5 8
+ 282 59
= 6964 6965
spec 73 1 3113
spec 6966 6672 6967
refl 6960
law 6969
subst 6963 6959 6682 6968 6970
spec 6966 6877 6967
subst 6958 6960 6683 6971 6972
refl 6955
law 6974
subst 6957 6950 6683 6973 6975
+ 1 6952
= 6953 6977
refl 6951
law 6979
subst 6978 52 1 3121 6980
subst 6954 6955 6886 6976 6981
spec 3128 6878 3129
subst 6949 6951 6886 6982 6983
refl 6946
law 6985
subst 6948 6940 6886 6984 6986
+ 1 6943
= 6944 6988
= 6942 1
* 51 6878
+ 5415 6991
* 51 6882
+ 5415 6993
= 6994 1
+ 51 6991
+ 51 6993
= 6997 216
= 6993 1
* 51 6877
+ 55 7000
* 51 6881
+ 3535 7002
= 7003 1
+ 1 7000
+ 5 7002
= 7006 8
= 7002 1
* 51 6672
+ 55 7009
* 51 282
+ 3535 7011
= 7012 1
+ 1 7009
+ 5 7011
= 7015 8
spec 56 6672 653
refl 7014
law 7018
subst 7016 7009 6672 7017 7019
+ 1 7011
= 7012 7021
refl 7010
law 7023
subst 7022 55 1 3632 7024
subst 7013 7014 6877 7020 7025
spec 4534 1 4535
spec 4533 6672 7027
subst 7008 7010 6877 7026 7028
refl 7005
law 7030
subst 7007 7000 6877 7029 7031
+ 1 7002
= 7003 7033
refl 7001
law 7035
subst 7034 55 1 3632 7036
subst 7004 7005 6878 7032 7037
spec 4533 6877 7027
subst 6999 7001 6878 7038 7039
refl 6996
law 7041
subst 6998 6991 6878 7040 7042
+ 1 6993
= 6994 7044
refl 6992
law 7046
subst 7045 5415 51 5430 7047
subst 6995 6996 6879 7043 7048
spec 5437 6878 5438
subst 6990 6992 6879 7049 7050
refl 6941
law 7052
subst 6989 6939 6879 7051 7053
subst 6945 6946 6887 6987 7054
spec 3231 1 3232
spec 3230 6879 7056
subst 6885 6941 6887 7055 7057
subst 6885 6887 6688 6938 7058
* 216 6690
* 3227 6693
= 7061 3228
= 6693 1
* 216 216
* 3227 3227
= 7065 1
+ 216 6877
spec 5289 6877 5860
* 1 216
+ 5435 7069
* 51 3227
* 5 3227
+ 7071 7072
= 7073 1
+ 216 7069
+ 3227 7072
= 7076 5288
= 7072 1
+ 52 6672
+ 3059 282
+ 1 282
= 7080 7081
refl 7079
law 7083
subst 7082 52 1 3121 7084
spec 3128 1 3129
subst 7078 7079 6877 7085 7086
refl 7075
law 7088
subst 7077 7069 6877 7087 7089
+ 1 7072
= 7073 7091
= 7071 1
+ 5415 3535
= 7094 1
+ 51 55
+ 51 3535
= 7097 216
refl 7096
law 7099
subst 7098 55 1 3632 7100
+ 1 3535
= 7094 7102
refl 5436
law 7104
subst 7103 5415 51 5430 7105
subst 7095 7096 216 7101 7106
spec 5437 1 5438
subst 7093 5436 216 7107 7108
refl 7070
law 7110
subst 7092 5435 216 7109 7111
subst 7074 7075 7067 7090 7112
spec 3230 216 7056
subst 7066 7070 7067 7113 7114
subst 7066 7067 6879 7068 7115
* 216 193
* 3227 6
= 7118 3228
refl 7117
law 7120
subst 7119 193 216 5189 7121
* 1 6
= 6693 7123
refl 6690
law 7125
subst 7124 193 216 5189 7126
subst 7063 7117 7064 7122 7127
subst 7063 7064 6879 7116 7128
refl 7060
law 7130
subst 7062 6690 6879 7129 7131
* 1 6693
= 6694 7133
refl 6691
law 7135
subst 7134 193 216 5189 7136
subst 6876 7060 6880 7132 7137
subst 6876 6880 6688 7059 7138
refl 6692
law 7140
subst 6875 6691 6688 7139 7141
subst 6697 6857 6698 6874 7142
subst 6697 6698 6689 6856 7143
subst 6696 6692 6689 7144 7141
+ 51 216
+ 51 6877
* 7146 7147
+ 51 3227
+ 51 6881
* 7149 7150
= 7151 1
+ 1 6886
+ 51 7153
+ 7147 7154
+ 5 6888
+ 51 7156
+ 7150 7157
= 7158 1
+ 6877 7154
+ 51 7160
+ 6881 7157
+ 51 7162
= 7163 216
= 7162 1
+ 6672 7154
+ 1 7166
+ 282 7157
+ 5 7168
= 7169 8
= 7168 1
+ 6672 7153
+ 51 7172
+ 282 7156
+ 51 7174
= 7175 216
= 7174 1
spec 6910 6886 6911
subst 7177 6904 6686 6915 7178
refl 7173
law 7180
subst 7176 7172 6686 7179 7181
spec 6746 7153 6753
subst 7171 7173 6714 7182 7183
refl 7167
law 7185
subst 7170 7166 6714 7184 7186
spec 6917 7154 6918
subst 7165 7167 6715 7187 7188
subst 7165 6715 6688 6716 7189
refl 7161
law 7191
subst 7164 7160 6688 7190 7192
+ 7150 1
+ 51 6916
= 7194 7195
spec 5290 6877 5291
spec 7196 7154 7197
subst 7159 7161 6689 7193 7198
* 51 7147
* 216 7147
+ 7200 7201
* 51 7150
* 3227 7150
+ 7203 7204
= 7205 1
+ 7147 7201
+ 7150 7204
= 7208 7194
= 7204 1
+ 1 6682
+ 7147 7211
+ 5 6699
+ 7150 7213
= 7214 1
+ 6877 7211
+ 51 7216
+ 6881 7213
+ 51 7218
= 7219 216
= 7218 1
+ 6672 7211
+ 1 7222
+ 282 7213
+ 5 7224
= 7225 8
spec 6910 6682 6911
refl 7223
law 7228
subst 7226 7222 6886 7227 7229
spec 6917 7211 6918
subst 7221 7223 7153 7230 7231
refl 7217
law 7233
subst 7220 7216 7153 7232 7234
spec 7196 7211 7197
subst 7215 7217 7154 7235 7236
* 1 7147
+ 7200 7238
* 5 7150
+ 7203 7240
= 7241 1
+ 7147 7238
+ 7150 7240
= 7244 7194
= 7240 1
+ 52 6959
+ 3059 6961
= 7248 1
+ 1 6959
+ 5 6961
= 7251 8
refl 7250
law 7253
subst 7252 6959 6682 6968 7254
+ 1 6961
= 7248 7256
refl 7247
law 7258
subst 7257 52 1 3121 7259
subst 7249 7250 7211 7255 7260
spec 3128 6877 3129
subst 7246 7247 7211 7261 7262
refl 7243
law 7264
subst 7245 7238 7211 7263 7265
+ 1 7240
= 7241 7267
= 7203 1
+ 5415 7000
+ 5415 7002
= 7271 1
+ 51 7000
+ 51 7002
= 7274 216
refl 7273
law 7276
subst 7275 7000 6877 7029 7277
= 7271 7033
refl 7270
law 7280
subst 7279 5415 51 5430 7281
subst 7272 7273 7147 7278 7282
spec 5437 6877 5438
subst 7269 7270 7147 7283 7284
refl 7239
law 7286
subst 7268 7200 7147 7285 7287
subst 7242 7243 7212 7266 7288
spec 3230 7147 7056
subst 7210 7239 7212 7289 7290
subst 7210 7212 7154 7237 7291
refl 7207
law 7293
subst 7209 7201 7154 7292 7294
+ 1 7204
= 7205 7296
refl 7202
law 7298
subst 7297 7200 7147 7285 7299
subst 7206 7207 7155 7295 7300
* 7149 1
+ 55 3228
= 7302 7303
spec 3231 216 3232
spec 7304 7147 7305
subst 7152 7202 7155 7301 7306
subst 7152 7155 6689 7199 7307
* 193 1
s 7309
* 7146 7310
* 7149 6679
= 7312 7302
= 6679 1
+ 6877 51
+ 6881 51
= 7316 1
+ 51 6672
+ 1 7318
spec 4566 6672 4568
+ 6672 51
+ 1 7321
+ 282 51
+ 5 7323
= 7324 8
= 6744 7081
spec 15 6672 653
spec 7326 51 7327
refl 7322
law 7329
subst 7325 7321 7318 7328 7330
spec 6917 51 6918
subst 7317 7322 7319 7331 7332
subst 7317 7319 7147 7320 7333
s 6877
= 1 7316
+ 6877 0
s 7337
+ 6881 0
s 7339
= 7340 193
add0 6877
law 7342
refl 7338
law 7344
subst 7341 7337 6877 7343 7345
addS 6877 0
law 7347
subst 7317 7338 7335 7346 7348
refl 7315
law 7350
subst 7336 7315 7335 7349 7351
= 6679 193
= 6678 1
* 216 1
* 3227 5
= 7356 1
+ 55 6672
+ 3535 282
= 7359 7081
refl 7358
law 7361
subst 7360 55 1 3632 7362
spec 3230 1 7056
subst 7357 7358 6877 7363 7364
= 6678 64
refl 7309
law 7367
subst 7366 193 216 5189 7368
subst 7354 7355 6877 7365 7369
refl 7310
law 7371
subst 7353 7309 6877 7370 7372
subst 7314 7335 7315 7352 7373
subst 7314 7315 7147 7334 7374
refl 7311
law 7376
subst 7313 7310 7147 7375 7377
* 1 6679
= 6680 7379
s 193
= 6677 1
+ 216 51
+ 3227 51
= 7384 1
+ 51 5104
+ 51 5071
= 7387 216
refl 7386
law 7389
subst 7388 5104 216 5172 7390
spec 5289 51 5860
subst 7385 7386 7146 7391 7392
s 216
= 1 7384
+ 216 0
s 7396
+ 3227 0
s 7398
= 7399 193
add0 216
law 7401
refl 7397
law 7403
subst 7400 7396 216 7402 7404
addS 216 0
law 7406
subst 7385 7397 7394 7405 7407
refl 7383
law 7409
subst 7395 7383 7394 7408 7410
= 6677 193
refl 7381
law 7413
subst 7412 193 216 5189 7414
subst 7382 7394 7383 7411 7415
subst 7382 7383 7146 7393 7416
* 7381 7310
refl 7418
law 7419
subst 7380 7381 7146 7417 7420
subst 6681 7311 7148 7378 7421
subst 6681 7148 6689 7308 7422
subst 6681 6689 6692 7145 7423
subst 6675 193 5 6676 7424
mp 6668 6669 7425
intro 7426
mp 6665 653 7427
intro 7428
gen 7429
mp 196 6658 7430
intro 7431
dne 7432
intro 7433
gen 7434
mp 290 6656 7435
intro 7436
spec 198 1 653
= 0 1
imp 7439 89
imp 279 7440
spec 189 0 653
spec 7441 1 7442
mp 279 7443 653
subst 1779 1 0 653 1908
mp 7439 7444 7445
intro 7446
mp 192 7438 7447
intro 7448
gen 7449
mp 281 7437 7450
intro 7451
imp 255 89
all 7453
= 1563 17
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
imp 591 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
* 193 5
spec 239 7465 653
spec 7464 17 7466
imp 599 89
all 7468
imp 7469 89
spec 7468 1 653
imp 1570 599
* 336 1
+ 7473 5
= 7474 487
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 630 7479
imp 7480 89
imp 7481 709
all 7482
= 248 494
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 246 7488
imp 7489 89
= 494 257
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 246 7495
imp 7496 89
imp 7490 7497
all 7498
all 7499
spec 268 112 653
spec 7500 17 7501
spec 7483 5 7502
spec 7472 1 7503
mp 255 7504 653
mp 264 7471 7505
intro 7506
mp 7470 653 7507
intro 7508
gen 7509
mp 7454 7467 7510
intro 7511
dne 7512
gen 7513
gen 7514
gen 7515
mp 275 7452 7516
intro 7517
mp 254 653 1709
intro 7519
dne 7520
mp 246 653 7521
mp 252 653 653
intro 7523
intro 7524
mp 254 653 7525
intro 7526
dne 7527
spec 435 1 653
= 319 1
= 1 1722
subst 7531 248 127 653 1733
subst 7530 248 257 1734 7532
mp 258 7529 7533
intro 7534
mp 437 653 7535
intro 7536
gen 7537
mp 251 7528 7538
intro 7539
dne 7540
mp 261 7522 7541
intro 7542
intro 7543
gen 7544
gen 7545
gen 7546
gen 7547
mp 269 7518 7548
intro 7549
= 228 168
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 226 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 238 7560
all 7561
= 7 168
imp 7563 89
all 7564
imp 7565 89
+ 6659 5
= 7567 0
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7566 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
ind 238
+ 58 0
= 7579 0
imp 7580 89
all 7581
imp 7582 89
imp 7583 89
imp 220 7584
imp 7585 89
spec 7575 0 653
mp 220 653 5820
* 193 0
+ 7589 0
= 7590 0
spec 7581 0 653
* 6 0
+ 7593 0
= 7594 1
mul0 193
law 7596
add0 7589
law 7598
subst 7595 7589 0 7597 7599
mp 7591 7592 7600
intro 7601
mp 7583 7588 7602
intro 7603
mp 7586 7587 7604
intro 7605
mp 7577 7578 7606
+ 546 5
= 7608 222
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 4735 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
mp 232 653 653
intro 7619
intro 7620
mp 234 653 7621
intro 7622
dne 7623
+ 1775 5
= 7625 536
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 4830 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
= 6 222
imp 7636 89
s 168
+ 7638 1
= 7639 536
imp 7640 89
all 7641
imp 7642 89
+ 546 168
= 7644 222
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7643 7649
imp 7650 89
spec 7633 6 653
imp 5126 89
s 222
+ 7654 1
= 7655 5
imp 7656 89
all 7657
imp 7658 89
imp 7653 7659
imp 735 7660
spec 210 6 653
spec 7661 222 7662
mp 661 7663 653
mp 7637 7664 653
mp 7643 653 7665
+ 227 6
= 7667 168
spec 7646 1 653
+ 543 168
= 7670 1
s 228
s 1756
= 7673 193
refl 7672
law 7675
subst 7674 228 17 653 7676
addS 227 5
law 7678
subst 7671 7672 168 7677 7679
mp 7668 7669 7680
intro 7681
mp 7648 7666 7682
intro 7683
mp 7651 7652 7684
intro 7685
mp 7635 653 7686
intro 7687
+ 546 0
= 7689 222
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 2559 7694
imp 7695 89
spec 7633 0 653
spec 220 112 653
mp 2559 653 7698
* 222 193
+ 7700 0
= 7701 168
spec 7691 193 653
+ 2214 0
= 7704 1
+ 227 222
= 2054 1
+ 64 1
+ 64 168
= 7708 7709
= 1 536
subst 5125 6 222 653 5147
refl 222
law 7713
subst 7711 222 6 7712 7714
+ 58 6
refl 7716
law 7717
subst 7710 6 222 7715 7718
subst 7707 7667 168 7680 7719
mulS 222 1
law 7721
add0 7700
law 7723
subst 7705 7700 7706 7722 7724
subst 7705 7706 168 7720 7725
mp 7702 7703 7726
intro 7727
mp 7693 7699 7728
intro 7729
mp 7696 7697 7730
intro 7731
mp 7635 653 7732
intro 7733
mp 7637 7688 7734
intro 7735
dne 7736
mp 7635 653 7737
intro 7738
gen 7739
mp 231 7624 7740
intro 7741
dne 7742
intro 7743
mp 234 653 1943
intro 7745
dne 7746
mp 226 7744 7747
mp 7618 653 7748
intro 7749
gen 7750
mp 237 653 7751
intro 7752
dne 7753
intro 7754
gen 7755
mp 7562 7607 7756
gen 7757
mp 240 7550 7758
intro 7759
imp 97 220
spec 175 0 653
spec 7761 1 7762
mp 97 7763 4717
gen 7764
mp 221 7760 7765
intro 7766
spec 748 1 749
spec 4711 5 7768
spec 1268 1 1269
mp 108 7770 653
mp 187 7771 653
mp 186 7769 7772
mp 204 7773 653
mp 725 726 7774
intro 7775
dne 7776
intro 7777
intro 7778
gen 7779
gen 7780
mp 215 7767 7781
intro 7782
mp 192 7438 653
= 537 112
imp 7785 89
all 7786
imp 7787 89
spec 7786 1 653
+ 536 5
= 7790 1
= 1 133
refl 135
law 7793
subst 7792 135 17 653 7794
subst 2876 17 135 7795 2883
= 7790 128
+ 51 1759
+ 112 193
+ 127 6
= 1 7800
= 7800 1
+ 112 216
+ 127 3227
= 7804 1
+ 51 113
+ 51 3795
= 7807 216
spec 3465 1 3466
refl 7806
law 7810
subst 7808 113 1759 7809 7811
+ 127 216
+ 51 128
= 7813 7814
spec 3477 51 3478
spec 7815 1 7816
subst 7805 7806 7798 7812 7817
= 7800 128
refl 7799
law 7820
subst 7819 193 216 5189 7821
subst 7802 7803 7798 7818 7822
subst 7801 7799 7798 7823 7821
+ 3873 1
+ 3208 5
= 7826 1
+ 3208 1
= 7828 7814
spec 5290 112 5291
spec 7829 1 7830
subst 7827 7806 7798 7812 7831
= 7790 13
refl 727
law 7834
subst 7833 222 3873 4099 7835
subst 7791 7825 7798 7832 7836
subst 7791 7798 7799 7824 7837
subst 7797 193 5 6676 7838
subst 7791 135 17 7796 7839
mp 4706 7789 7840
intro 7841
mp 7788 653 7842
intro 7843
gen 7844
mp 196 7784 7845
intro 7846
dne 7847
mp 4709 653 7848
intro 7849
= 112 1
= 112 113
= 1 4085
refl 5131
law 7854
subst 7853 5131 17 6236 7855
subst 7852 0 1 7445 7856
subst 7851 25 5 653 7857
mp 37 653 7858
intro 7859
dne 7860
mp 4709 653 7861
intro 7862
mp 192 7850 7863
intro 7864
dne 7865
mp 4709 653 7866
intro 7867
gen 7868
mp 107 653 7869
intro 7870
dne 7871
intro 7872
intro 7873
gen 7874
gen 7875
mp 211 7783 7876
intro 7877
imp 186 89
= 8 168
imp 7880 89
all 7881
imp 7882 89
imp 7879 7883
all 7884
imp 206 7885
all 7886
imp 97 89
= 8 0
imp 7889 89
all 7890
imp 7891 89
imp 7888 7892
all 7893
ind 206
mp 97 653 4717
intro 7896
dne 7897
intro 7898
gen 7899
mp 7894 7895 7900
= 25 222
imp 7902 89
all 7903
imp 7904 89
= 8 536
imp 7906 89
all 7907
imp 7908 89
spec 175 1 653
spec 174 17 7910
imp 2491 89
imp 7912 318
spec 7913 1 653
= 537 6
imp 7915 89
all 7916
imp 7917 89
imp 2491 7918
spec 175 17 653
spec 7919 1 7920
mp 121 7921 653
subst 745 193 5 6676 7922
mp 4709 653 7923
intro 7924
mp 2323 7914 7925
mp 468 7911 7926
subst 7909 193 5 6676 7927
mp 7905 653 7928
intro 7929
gen 7930
mp 196 7784 7931
intro 7932
dne 7933
mp 7883 653 7934
intro 7935
= 8 222
imp 7937 89
all 7938
imp 7939 89
spec 97 6 653
subst 7940 0 1 7445 7941
mp 7883 653 7942
intro 7943
mp 192 7936 7944
intro 7945
dne 7946
intro 7947
gen 7948
intro 7949
gen 7950
mp 7887 7901 7951
mp 207 7878 7952
intro 7953
= 193 0
imp 7955 89
= 6 193
imp 7957 89
all 7958
imp 7959 89
imp 7956 7960
imp 198 7961
all 7962
= 0 0
imp 7964 89
= 0 193
imp 7966 89
all 7967
imp 7968 89
imp 7965 7969
ind 198
refl 0
law 7972
mp 7964 653 7973
intro 7974
dne 7975
intro 7976
mp 7970 7971 7977
= 193 193
spec 7958 1 653
refl 193
law 7981
mp 7979 7980 7982
intro 7983
intro 7984
intro 7985
gen 7986
mp 7963 7978 7987
mp 199 7954 7988
intro 7989
mp 186 7769 653
spec 110 1 653
spec 109 5 7992
subst 1299 5 1 653 1301
mp 1779 7993 7994
mp 204 7991 7995
mp 725 726 7996
intro 7997
intro 7998
gen 7999
gen 8000
mp 190 7990 8001
intro 8002
nz 1
law 8004
+ 5 193
= 8006 5129
+ 1 6
= 8008 5177
= 6 0
imp 8009 8010
+ 1 168
= 8012 13
= 168 5
imp 8013 8014
all 8015
spec 46 193 653
spec 8016 0 8017
spec 8011 5 8018
+ 17 6
= 8020 1
= 1 5131
refl 5129
law 8023
subst 8022 5129 5 5135 8024
subst 5838 5 5129 8025 653
+ 17 3227
= 8027 1
+ 17 216
= 8029 5848
spec 3318 51 3319
spec 8030 1 8031
subst 8028 4565 5835 5846 8032
= 8020 25
refl 8006
law 8035
subst 8034 193 216 5189 8036
subst 8021 4564 5835 8033 8037
subst 8021 5835 7 5858 8038
subst 8021 7 5129 8026 8039
mp 8007 8019 8040
mp 7955 8005 8041
mp 89 653 8042
intro 8043
gen 8044
mp 179 653 8045
intro 8046
dne 8047
intro 8048
gen 8049
mp 182 8003 8050
intro 8051
spec 5157 1 653
+ 222 5
= 8054 193
= 1 135
refl 25
law 8057
subst 8056 25 5 653 8058
subst 1299 5 25 8059 1301
= 8054 1
+ 51 42
s 25
s 135
= 1 8064
= 8064 1
+ 42 51
+ 5 112
+ 8068 51
= 8069 1
+ 1 5839
spec 4566 17 4568
+ 1 5069
+ 5 4081
= 8074 8
refl 8073
law 8076
subst 8075 5069 5839 6231 8077
+ 8068 1
= 8079 3316
spec 22 17 3008
spec 8080 51 8081
subst 8070 8073 8071 8078 8082
subst 8070 8071 8062 8072 8083
s 42
= 1 8069
+ 42 0
s 8087
+ 8068 0
s 8089
= 8090 193
add0 42
law 8092
refl 8088
law 8094
subst 8091 8087 42 8093 8095
addS 42 0
law 8097
subst 8070 8088 8085 8096 8098
refl 8067
law 8100
subst 8086 8067 8085 8099 8101
= 8064 193
spec 6229 1 6230
refl 8063
law 8105
subst 8103 25 42 8104 8106
subst 8066 8085 8067 8102 8107
subst 8066 8067 8062 8084 8108
subst 8065 8063 8062 8109 8106
+ 3873 5
= 8111 1
+ 51 135
= 8113 216
refl 5848
law 8115
subst 8114 25 42 8104 8116
= 7825 7806
spec 5290 17 5291
spec 8118 1 8119
subst 8112 5848 8062 8117 8120
= 8054 13
refl 169
law 8123
subst 8122 168 5839 6246 8124
subst 8061 5847 8062 8121 8125
subst 8061 8062 8063 8110 8126
subst 8055 25 5 8060 8127
mp 170 8053 8128
intro 8129
mp 5159 653 8130
intro 8131
gen 8132
mp 107 653 8133
intro 8134
dne 8135
intro 8136
gen 8137
gen 8138
mp 176 8052 8139
intro 8140
spec 130 1 653
+ 113 5
= 8143 18
= 3796 113
= 3795 112
imp 8145 8146
+ 319 17
+ 8148 1
= 8149 8
= 8148 5
imp 8150 8151
all 8152
spec 40 113 653
spec 8153 17 8154
spec 8147 5 8155
+ 3795 17
= 8157 1
+ 1 8068
+ 133 5
= 1 8160
= 8160 1
+ 17 127
+ 8163 5
= 8164 1
+ 5 1759
spec 32 112 3334
+ 17 3795
= 8168 25
refl 3316
law 8170
subst 8169 113 1759 7809 8171
+ 8163 1
+ 17 128
= 8173 8174
spec 2965 112 2966
spec 8175 1 8176
subst 8165 3316 8166 8172 8177
subst 8165 8166 8159 8167 8178
= 8160 13
spec 3465 5 3466
refl 159
law 8182
subst 8180 135 8068 8181 8183
subst 8162 8079 8159 8179 8184
subst 8161 159 8159 8185 8183
+ 1759 5
+ 5 127
+ 8188 17
= 8189 1
+ 1 135
+ 5 133
= 8192 8
refl 8191
law 8194
subst 8193 135 8068 8181 8195
+ 8188 1
= 8197 3486
spec 22 112 3008
spec 8198 5 8199
subst 8190 8191 8159 8196 8200
= 8157 42
refl 8143
law 8203
subst 8202 113 1759 7809 8204
subst 8158 8187 8159 8201 8205
subst 8158 8159 159 8186 8206
subst 8158 159 18 653 8207
mp 8144 8156 8208
mp 114 8142 8209
intro 8210
mp 132 653 8211
intro 8212
gen 8213
mp 162 653 8214
intro 8215
dne 8216
intro 8217
gen 8218
gen 8219
gen 8220
mp 167 8141 8221
intro 8222
* 319 112
+ 8224 1
= 8225 146
imp 8226 89
all 8227
imp 8228 89
* 487 127
+ 8230 1
= 8231 8224
imp 8232 89
all 8233
imp 8234 89
+ 3703 3573
+ 8224 8236
= 8237 146
spec 8233 8236 653
+ 3728 64
+ 8230 8240
= 8241 4222
= 1 2845
refl 446
law 8244
subst 8243 446 127 653 8245
subst 1724 127 446 8246 1726
* 2845 5
+ 3728 8248
+ 8230 8249
* 2845 1
= 8250 8251
= 1 3795
refl 113
law 8254
subst 8253 113 17 653 8255
subst 2876 17 113 8256 2883
= 8250 1
+ 3703 3844
+ 2889 8259
+ 64 8260
* 446 113
* 2845 3795
= 1 8263
= 8263 1
+ 5 319
* 8266 1759
+ 17 487
* 8268 8188
= 8269 1
+ 64 3703
+ 2889 3844
+ 8271 8272
+ 3727 3728
* 127 487
+ 2908 8275
+ 8274 8276
= 8277 1
+ 3703 8272
+ 64 8279
+ 3728 8276
+ 3727 8281
= 8282 3746
+ 3728 2935
+ 2908 5275
= 8284 8285
spec 6290 2889 6291
spec 8286 3844 8287
refl 8280
law 8289
subst 8283 8279 8260 8288 8290
+ 8274 1
+ 3727 5275
= 8292 8293
spec 3864 3703 3865
spec 8294 8272 8295
subst 8278 8280 8261 8291 8296
* 5 1759
* 319 1759
+ 8298 8299
* 17 8188
* 487 8188
+ 8301 8302
= 8303 1
+ 8271 8299
+ 8274 8302
= 8306 8292
= 8302 1
+ 3224 8224
+ 3546 8230
= 8310 1
+ 2889 8224
+ 2908 8230
= 8313 2935
spec 3553 112 3554
refl 8312
law 8316
subst 8314 8224 3844 8315 8317
+ 1 8230
= 8310 8319
refl 8309
law 8321
subst 8320 3224 2889 3555 8322
subst 8311 8312 8272 8318 8323
* 487 8
+ 3546 3552
= 8325 8326
* 494 8
* 494 5
+ 8329 6434
= 8328 8330
all 8331
spec 74 319 653
spec 8332 1 8333
spec 8327 112 8334
subst 8308 8309 8272 8324 8335
refl 8305
law 8337
subst 8307 8299 8272 8336 8338
+ 1 8302
= 8303 8340
= 8301 1
+ 59 3703
+ 69 3728
= 8344 6108
refl 8343
law 8346
subst 8345 59 64 5335 8347
spec 3076 1 3077
spec 72 112 8349
subst 8342 8343 8271 8348 8350
refl 8300
law 8352
subst 8341 8298 8271 8351 8353
subst 8304 8305 8273 8339 8354
* 8268 1
+ 70 3552
= 8356 8357
* 135 1
+ 368 59
= 8359 8360
all 8361
spec 80 5 653
spec 8362 319 8363
spec 8358 1759 8364
subst 8270 8300 8273 8355 8365
subst 8270 8273 8261 8297 8366
* 8266 113
* 8268 3795
= 8369 8356
refl 8368
law 8371
subst 8370 113 1759 7809 8372
* 1 3795
= 8263 8374
spec 3170 5 3171
refl 8262
law 8377
subst 8375 446 8266 8376 8378
subst 8265 8368 8267 8373 8379
subst 8265 8267 8261 8367 8380
subst 8264 8262 8261 8381 8378
+ 2889 3703
+ 64 8383
+ 3844 8384
+ 2908 3728
+ 3727 8386
+ 8275 8387
= 8388 1
+ 3844 8383
+ 64 8390
+ 8275 8386
+ 3727 8392
= 8393 3746
= 8392 1
+ 3844 3703
+ 2889 8396
+ 8275 3728
+ 2908 8398
= 8399 2935
+ 8275 1
+ 1 8275
= 8401 8402
spec 15 3844 653
spec 8403 3703 8404
refl 8397
law 8406
subst 8400 8396 8259 8405 8407
+ 8275 2935
+ 2908 8401
= 8409 8410
* 319 494
+ 8412 8
+ 8412 1
+ 5 8414
= 8413 8415
all 8416
spec 34 3844 653
spec 8417 2889 8418
spec 8411 3703 8419
subst 8395 8397 8260 8408 8420
refl 8391
law 8422
subst 8394 8390 8260 8421 8423
+ 8275 3746
+ 3727 8401
= 8425 8426
spec 8417 64 8418
spec 8427 8383 8428
subst 8389 8391 8261 8424 8429
* 446 1
+ 3703 8431
+ 3844 8432
+ 8275 8249
= 8434 8401
= 8249 1
+ 64 2889
+ 3703 8437
+ 3727 2908
+ 3728 8439
= 8440 1
+ 3703 2889
+ 64 8442
+ 3728 2908
+ 3727 8444
= 8445 3746
spec 6109 2889 6110
refl 8443
law 8448
subst 8446 8442 8383 8447 8449
+ 3728 3746
= 8451 8293
spec 6290 64 6291
spec 8452 2889 8453
subst 8441 8443 8384 8450 8454
= 8249 5275
= 8248 1
* 8266 1
* 8268 5
= 8459 1
+ 59 3224
+ 69 3546
= 8462 1
+ 64 3224
+ 3727 3546
= 8465 3746
refl 8464
law 8467
subst 8466 3224 2889 3555 8468
= 8462 3559
refl 8461
law 8471
subst 8470 59 64 5335 8472
subst 8463 8464 8437 8469 8473
spec 8358 1 8364
subst 8460 8461 8437 8474 8475
= 8248 64
refl 8431
law 8478
subst 8477 446 8266 8376 8479
subst 8457 8458 8437 8476 8480
refl 8432
law 8482
subst 8456 8431 8437 8481 8483
subst 8436 8438 8384 8455 8484
refl 8433
law 8486
subst 8435 8432 8384 8485 8487
+ 1 8249
= 8250 8489
+ 8224 8432
refl 8491
law 8492
subst 8490 8224 3844 8315 8493
subst 8258 8433 8385 8488 8494
subst 8258 8385 8261 8430 8495
subst 8258 8261 8262 8382 8496
subst 8252 113 17 8257 8497
subst 8242 446 127 8247 8498
mp 8238 8239 8499
intro 8500
mp 8235 653 8501
intro 8502
gen 8503
mp 116 653 8504
intro 8505
dne 8506
mp 8229 653 8507
intro 8508
gen 8509
mp 131 653 8510
intro 8511
dne 8512
intro 8513
intro 8514
gen 8515
gen 8516
gen 8517
gen 8518
mp 158 8223 8519
intro 8520
+ 319 112
+ 8522 1
= 8523 133
imp 8524 89
all 8525
imp 8526 89
+ 487 127
+ 8528 1
= 8529 8522
imp 8530 89
all 8531
imp 8532 89
+ 8522 8
= 8534 133
spec 8531 8 653
+ 8528 18
= 8537 1759
+ 2845 1
= 8537 8539
= 8537 1
+ 112 319
+ 5 8542
+ 1 8543
+ 446 113
+ 2845 3795
= 1 8546
= 8546 1
+ 8266 1759
+ 8268 8188
= 8550 1
+ 1 8542
+ 5 8552
spec 32 8542 3334
+ 319 1759
+ 5 8555
+ 487 8188
+ 17 8557
= 8558 25
= 8557 1
+ 1 8522
+ 5 8528
= 8562 8
spec 3170 112 3171
refl 8561
law 8565
subst 8563 8522 8542 8564 8566
+ 487 8
+ 5 2521
= 8568 8569
+ 494 8
+ 5 1077
= 8571 8572
all 8573
spec 34 319 653
spec 8574 1 8575
spec 8570 112 8576
subst 8560 8561 8552 8567 8577
refl 8556
law 8579
subst 8559 8555 8552 8578 8580
+ 8268 1
+ 17 2521
= 8582 8583
spec 2965 319 2966
spec 8584 1759 8585
subst 8551 8556 8553 8581 8586
subst 8551 8553 8544 8554 8587
+ 8266 113
+ 8268 3795
= 8590 8582
refl 8589
law 8592
subst 8591 113 1759 7809 8593
+ 1 3795
= 8546 8595
refl 8545
law 8597
subst 8596 446 8266 8376 8598
subst 8548 8589 8549 8594 8599
subst 8548 8549 8544 8588 8600
subst 8547 8545 8544 8601 8598
+ 8542 13
+ 127 487
+ 8604 3017
= 8605 1
+ 1 8266
+ 112 8607
+ 5 8268
+ 127 8609
= 8610 1
+ 112 8266
+ 1 8612
+ 127 8268
+ 5 8614
= 8615 8
+ 127 25
= 8617 8174
spec 3477 5 3478
spec 8618 319 8619
refl 8613
law 8621
subst 8616 8612 8543 8620 8622
spec 3487 8266 3488
subst 8611 8613 8544 8623 8624
+ 319 13
+ 112 8626
+ 487 3017
+ 127 8628
= 8629 128
= 8628 1
+ 1 446
+ 5 2845
= 8633 8
refl 8632
law 8635
subst 8634 446 8266 8376 8636
spec 8570 5 8576
subst 8631 8632 8607 8637 8638
refl 8627
law 8640
subst 8630 8626 8607 8639 8641
+ 8604 1
+ 127 2521
= 8643 8644
+ 446 1
= 8646 3474
all 8647
spec 23 112 653
spec 8648 319 8649
spec 8645 13 8650
subst 8606 8627 8608 8642 8651
subst 8606 8608 8544 8625 8652
+ 8542 8
+ 8604 18
= 8655 8643
refl 8654
law 8657
subst 8656 8 13 3276 8658
+ 1 18
= 8537 8660
refl 8534
law 8662
subst 8661 8522 8542 8564 8663
subst 8541 8654 8603 8659 8664
subst 8541 8603 8544 8653 8665
subst 8541 8544 8545 8602 8666
subst 8540 113 17 8257 8667
subst 8538 446 127 8247 8668
mp 8535 8536 8669
intro 8670
mp 8533 653 8671
intro 8672
gen 8673
mp 116 653 8674
intro 8675
dne 8676
mp 8527 653 8677
intro 8678
gen 8679
mp 131 653 8680
intro 8681
dne 8682
intro 8683
intro 8684
gen 8685
gen 8686
gen 8687
gen 8688
mp 145 8521 8689
intro 8690
= 1060 112
imp 8692 89
all 8693
imp 8694 89
= 3485 17
spec 8693 8 653
+ 319 18
= 8698 1
= 8698 13
= 1 8148
refl 3795
law 8702
subst 8701 3795 112 653 8703
refl 112
law 8705
subst 4908 112 3795 8704 8706
+ 1 8188
+ 8148 5
= 1 8709
= 8709 1
+ 17 319
+ 8712 5
= 8713 1
+ 5 1758
spec 32 127 3334
+ 17 446
= 8717 25
spec 3241 1 3242
refl 3486
law 8720
subst 8718 128 1758 8719 8721
+ 8712 1
+ 17 1060
= 8723 8724
spec 2965 127 2966
spec 8725 1 8726
subst 8714 3486 8715 8722 8727
subst 8714 8715 8708 8716 8728
= 8709 13
spec 3241 5 3242
refl 3796
law 8732
subst 8730 3795 8188 8731 8733
subst 8711 8197 8708 8729 8734
subst 8710 3796 8708 8735 8733
+ 127 13
+ 319 3017
= 8738 1
+ 5 8148
= 8740 8
refl 8595
law 8742
subst 8741 3795 8188 8731 8743
all 8570
spec 34 127 653
spec 8745 1 8746
spec 3476 5 8747
subst 8739 8595 8708 8744 8748
= 8698 1060
refl 3485
law 8751
subst 8750 8 13 3276 8752
subst 8699 8737 8708 8749 8753
subst 8699 8708 3796 8736 8754
subst 8700 3795 112 8707 8755
subst 8699 113 17 8257 8756
mp 8696 8697 8757
intro 8758
mp 8695 653 8759
intro 8760
gen 8761
mp 116 653 8762
intro 8763
dne 8764
mp 2487 653 8765
intro 8766
gen 8767
mp 116 653 8768
intro 8769
dne 8770
intro 8771
intro 8772
gen 8773
gen 8774
gen 8775
mp 126 8691 8776
intro 8777
= 5129 1
spec 106 0 653
= 5131 1
subst 8781 5 1 653 5135
mp 8779 8780 8782
intro 8783
intro 8784
gen 8785
gen 8786
mp 111 8778 8787
intro 8788
= 5104 193
spec 100 51 653
= 1 6
subst 8792 193 216 5189 7982
subst 5176 216 193 8793 5172
mp 8790 8791 8794
intro 8795
gen 8796
mp 103 8789 8797
intro 8798
spec 95 1 653
spec 3 1 653
mp 3 8800 8801
intro 8802
gen 8803
mp 98 8799 8804
intro 8805
= 5177 1
spec 90 0 653
mp 8807 8808 5181
intro 8809
gen 8810
mp 93 8806 8811
intro 8812
* 69 193
* 5 193
* 17 8815
= 8814 8816
imp 84 8817
all 8818
* 59 0
* 1 0
* 5 8821
= 8820 8822
ind 84
* 69 0
= 8825 1
* 5 0
* 17 0
= 8828 70
= 1 8827
mul0 1
law 8831
refl 8821
law 8833
subst 8830 8821 0 8832 8834
refl 8827
law 8836
subst 8829 0 8821 8835 8837
= 1 8828
mul0 5
law 8840
subst 8839 8827 0 8841 8837
subst 7439 8827 8822 8838 8842
mul0 59
law 8844
subst 8826 0 8822 8843 8845
mp 8823 8824 8846
* 303 6
= 8848 1
+ 82 69
* 303 5
+ 8851 303
= 8852 1
+ 83 69
+ 6541 303
= 8855 1
+ 59 5
* 17 8857
+ 69 17
* 112 8859
= 8860 368
* 17 6
= 1 8862
mulS 5 1
law 8864
refl 8815
law 8866
subst 8863 8815 8857 8865 8867
refl 8858
law 8869
subst 8861 8857 8815 8868 8870
= 1 8860
+ 69 1
* 112 8873
+ 6541 368
= 8874 8875
spec 3932 59 3933
spec 8876 5 8877
subst 8872 8858 8854 8878 8870
subst 8856 8858 8816 8871 8879
= 8852 5640
refl 8850
law 8882
subst 8881 82 83 653 8883
subst 8853 8854 8816 8880 8884
mulS 69 1
law 8886
subst 8849 8850 8816 8885 8887
intro 8888
gen 8889
mp 8819 8847 8890
gen 8891
gen 8892
mp 87 8813 8893
intro 8894
+ 112 17
* 8896 5
= 8897 1
* 1 18
* 5 8896
= 8900 1
+ 5211 64
+ 3703 3727
= 8903 1
+ 70 64
+ 148 3727
+ 148 1
= 8906 8907
spec 66 1 653
spec 65 5 8909
refl 8905
law 8911
subst 8908 64 59 8910 8912
+ 1 3727
= 8903 8914
spec 65 17 8909
refl 8902
law 8917
subst 8915 5211 70 8916 8918
subst 8904 8905 77 8913 8919
* 5 113
+ 3703 59
= 8921 8922
spec 73 17 3113
spec 8923 5 8924
subst 8901 8902 77 8920 8925
* 8896 1
* 1 8896
= 8927 8928
spec 66 18 653
spec 8929 1 8930
subst 8898 8899 77 8926 8931
gen 8932
gen 8933
gen 8934
mp 81 8895 8935
intro 8936
* 17 8006
* 17 193
+ 69 8939
= 8938 8940
imp 72 8941
all 8942
* 5 5177
+ 59 8827
= 8944 8945
ind 72
* 17 5129
= 8948 1
= 69 1
+ 59 0
+ 69 0
= 8952 8873
refl 8951
law 8954
subst 8953 0 8827 8842 8955
= 1 8952
add0 59
law 8958
subst 8957 8951 59 8959 8955
subst 8950 8951 8945 8956 8960
= 8948 70
refl 8944
law 8963
subst 8962 5177 1 5181 8964
subst 8949 59 8945 8961 8965
mp 8946 8947 8966
* 112 8020
= 8968 1
* 17 9
s 18
* 112 8971
= 8972 1
+ 68 17
* 112 18
+ 8975 112
= 8976 1
+ 71 17
+ 303 148
+ 8979 112
= 8980 1
+ 70 17
+ 69 8982
+ 148 112
+ 303 8984
+ 303 1
= 8985 8986
* 112 6
= 1 8988
mulS 17 1
law 8990
refl 8939
law 8992
subst 8989 8939 8982 8991 8993
refl 8983
law 8995
subst 8987 8982 8939 8994 8996
+ 8979 1
+ 303 8907
= 8998 8999
+ 3698 5
+ 9001 1
+ 3698 8
= 9002 9003
all 9004
spec 23 69 653
spec 9005 70 9006
spec 9000 17 9007
subst 8981 8983 8940 8997 9008
= 8976 1759
refl 8974
law 9011
subst 9010 68 71 653 9012
subst 8977 8978 8940 9009 9013
mulS 17 8
law 9015
subst 8973 8974 8940 9014 9016
= 8968 368
addS 5 1
law 9019
refl 8938
law 9021
subst 9018 8006 9 9020 9022
subst 8969 8970 8940 9017 9023
intro 9024
gen 9025
mp 8943 8967 9026
gen 9027
gen 9028
mp 75 8937 9029
intro 9030
= 8815 7465
imp 65 9032
all 9033
= 8821 48
ind 65
= 8827 1
* 0 5
= 1 9038
spec 49 1 653
refl 48
law 9041
subst 9039 48 0 9040 9042
subst 9037 0 48 9043 8832
mp 9035 9036 9044
= 8862 1
= 8859 1
+ 64 5
* 6 17
= 1 9049
spec 62 1 653
spec 61 5 9051
refl 7465
law 9053
subst 9050 7465 9048 9052 9054
= 8859 42
refl 8857
law 9057
subst 9056 59 64 653 9058
subst 9047 9048 7465 9055 9059
subst 9046 8857 7465 9060 8865
intro 9061
gen 9062
mp 9034 9045 9063
gen 9064
mp 67 9031 9065
intro 9066
* 6 193
+ 8815 193
= 9068 9069
imp 61 9070
all 9071
+ 8821 0
= 7589 9073
ind 61
= 7593 1
+ 8827 0
= 1 9077
add0 8821
law 9079
refl 9073
law 9081
subst 9078 9073 8821 9080 9082
subst 7439 8821 9073 9083 8835
subst 9076 0 9073 9084 7597
mp 9074 9075 9085
* 168 6
= 9087 1
+ 6073 168
= 9089 1
+ 60 6
+ 69 5
+ 9092 168
= 9093 1
+ 60 5
s 9095
+ 9092 17
s 9097
= 9098 1
+ 8857 1
s 9100
+ 8859 5
s 9102
= 9103 1
+ 8857 193
+ 8859 6
= 9106 8008
refl 9105
law 9108
subst 9107 8857 8815 8868 9109
= 1 9106
addS 8857 1
law 9112
subst 9111 9105 9101 9113 9109
subst 9104 9105 9069 9110 9114
= 9098 193
+ 9092 1
+ 8873 5
= 9117 9118
+ 416 1
+ 8986 5
= 9120 9121
all 9122
spec 29 59 653
spec 9123 1 9124
spec 9119 5 9125
refl 9096
law 9127
subst 9116 9095 9100 9126 9128
subst 9099 9101 9069 9115 9129
addS 60 5
law 9131
subst 9094 9096 9069 9130 9132
= 9089 8012
subst 9134 58 60 653 7718
subst 9090 9091 9069 9133 9135
mulS 6 1
law 9137
subst 9088 7716 9069 9136 9138
intro 9139
gen 9140
mp 9072 9086 9141
gen 9142
mp 63 9067 9143
intro 9144
* 51 193
= 9146 193
imp 56 9147
all 9148
* 51 0
= 9150 0
ind 56
mul0 51
law 9153
mp 9151 9152 9154
* 51 6
= 9156 1
+ 55 51
+ 3535 51
= 9159 1
+ 55 0
s 9161
+ 3535 0
s 9163
= 9164 1
s 55
s 3535
= 9167 193
refl 9166
law 9169
subst 9168 55 1 653 9170
= 9164 193
add0 55
law 9173
refl 9162
law 9175
subst 9172 9161 55 9174 9176
subst 9165 9166 193 9171 9177
addS 55 0
law 9179
subst 9160 9162 193 9178 9180
mulS 51 1
law 9182
subst 9157 9158 193 9181 9183
intro 9184
gen 9185
mp 9149 9155 9186
mp 57 9145 9187
intro 9188
= 3059 1
+ 8821 1
+ 8827 5
= 9192 1
= 9192 13
refl 9191
law 9195
subst 9194 8821 0 8832 9196
subst 9193 2 1 8801 9197
mulS 1 0
law 9199
subst 9190 9191 1 9198 9200
gen 9201
mp 54 9189 9202
intro 9203
* 0 193
= 9205 0
imp 49 9206
all 9207
* 0 0
= 9209 0
ind 49
mul0 0
law 9212
mp 9210 9211 9213
* 0 6
= 9215 1
+ 48 0
+ 9038 0
= 9218 1
add0 48
law 9220
subst 9219 48 0 653 9221
mulS 0 1
law 9223
subst 9216 9217 0 9222 9224
intro 9225
gen 9226
mp 9208 9214 9227
mp 50 9204 9228
intro 9229
= 113 25
imp 9231 1755
= 128 8
= 127 5
imp 9233 9234
all 9235
spec 40 17 653
spec 9236 5 9237
spec 9232 1 9238
= 135 1
= 8068 1
spec 14 5 5171
subst 9241 13 8 9242 653
subst 9240 42 8 9243 8104
mp 36 9239 9244
intro 9245
gen 9246
gen 9247
gen 9248
mp 47 9230 9249
intro 9250
+ 17 193
= 9252 8006
imp 9253 37
imp 38 9254
all 9255
= 5129 5177
imp 9257 104
ind 38
subst 8781 5177 1 5181 653
subst 1265 5129 1 9260 8025
intro 9261
mp 9258 9259 9262
= 8063 9
inj 25 8
law 9265
+ 112 6
= 9267 1
subst 9268 8006 9 9020 653
= 1 9267
addS 17 1
law 9271
refl 9252
law 9273
subst 9270 9252 8063 9272 9274
subst 8066 9252 9 9269 9275
mp 9264 9266 9276
mp 36 653 9277
intro 9278
intro 9279
gen 9280
mp 9256 9263 9281
gen 9282
gen 9283
mp 41 9251 9284
intro 9285
+ 112 18
= 9287 1
+ 8896 5
= 9289 1
+ 3017 1
+ 17 112
+ 9292 1
= 9293 3773
spec 2965 17 2966
spec 9294 1 9295
= 9289 13
spec 6229 5 6230
refl 19
law 9299
subst 9297 18 3017 9298 9300
subst 9290 9291 31 9296 9301
= 1 9289
+ 8896 1
= 9304 3772
spec 3798 5 3799
spec 9305 1 9306
subst 9303 19 20 9307 9300
subst 9288 19 31 9302 9308
gen 9309
gen 9310
gen 9311
mp 35 9286 9312
intro 9313
+ 17 13
+ 135 17
= 1 9316
spec 3798 1 3799
spec 2964 5 9318
refl 26
law 9320
subst 9317 26 9315 9319 9321
= 9287 113
refl 20
law 9324
subst 9323 8 13 3276 9325
subst 9288 9315 26 9322 9326
subst 9290 20 26 9327 9307
gen 9328
gen 9329
gen 9330
mp 30 9314 9331
intro 9332
+ 18 193
+ 17 8006
= 9334 9335
imp 21 9336
all 9337
+ 8 0
+ 5 5177
= 9339 9340
ind 21
+ 18 0
= 9343 1
= 18 25
= 1 5129
refl 5177
law 9347
subst 9346 5177 1 5181 9348
refl 8
law 9350
subst 9345 1 5177 9349 9351
add0 8
law 9353
subst 9344 8 9340 9352 9354
mp 9341 9342 9355
+ 8896 6
= 9357 1
s 19
s 9289
= 9360 1
s 20
s 9287
= 9363 1
+ 17 9
+ 112 8971
= 9366 113
= 1 8020
subst 9368 8006 9 9020 8036
refl 9365
law 9370
subst 9367 9 8006 9369 9371
= 1 9366
addS 17 8
law 9374
subst 9373 9365 9362 9375 9371
subst 9364 9365 9335 9372 9376
= 9360 193
refl 9359
law 9379
subst 9378 19 20 653 9380
subst 9361 9362 9335 9377 9381
addS 18 1
law 9383
subst 9358 9359 9335 9382 9384
intro 9385
gen 9386
mp 9338 9356 9387
gen 9388
gen 9389
mp 24 9333 9390
intro 9391
= 8006 5830
imp 14 9393
all 9394
= 5177 2
ind 14
+ 0 5
= 1 9398
refl 2
law 9400
subst 9399 2 1 8801 9401
subst 8779 1 2 9402 5181
mp 9396 9397 9403
= 8971 1
s 13
= 1 5833
spec 11 1 653
spec 10 5 9408
subst 9407 5830 9406 9409 5864
= 8971 193
refl 9
law 9412
subst 9411 8 13 653 9413
subst 9405 9406 5830 9410 9414
subst 8021 9 5830 9415 9020
intro 9416
gen 9417
mp 9395 9404 9418
gen 9419
mp 16 9392 9420
intro 9421
+ 6 193
s 8006
= 9423 9424
imp 10 9425
all 9426
+ 193 0
= 9428 5178
ind 10
+ 6 0
= 9431 1
subst 7957 1 5177 9349 7982
add0 193
law 9434
subst 9432 193 5178 9433 9435
mp 9429 9430 9436
+ 168 6
= 9438 1
s 7
s 5836
= 9441 1
s 9
s 8971
= 9444 193
refl 9443
law 9446
subst 9445 9 8006 9369 9447
= 9441 193
refl 9440
law 9450
subst 9449 7 9 653 9451
subst 9442 9443 9424 9448 9452
addS 6 1
law 9454
subst 9439 9440 9424 9453 9455
intro 9456
gen 9457
mp 9427 9437 9458
gen 9459
mp 12 9422 9460
intro 9461
+ 0 193
= 9463 193
imp 3 9464
all 9465
+ 0 0
= 9467 0
ind 3
add0 0
law 9470
mp 9468 9469 9471
+ 0 6
= 9473 1
s 2
s 9398
= 9476 193
refl 9475
law 9478
subst 9477 2 1 653 9479
addS 0 1
law 9481
subst 9474 9475 193 9480 9482
intro 9483
gen 9484
mp 9466 9472 9485
mp 4 9462 9486"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 3
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 3 result2
    (link Peanis.Theory.pa target part2.rest 3 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 3 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n4 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False)))) → (((∀ n4 : Nat, (((n0 + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n2) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n4 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)) → False)) → False) → False)) → False))))) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → ((∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → ((∃ n5 : Nat, ((n4 + n5) = n2)) → (∃ n5 : Nat, ((n4 * n5) = n3))))) → ((∃ n4 : Nat, ((n0 + n4) = n3)) → (∃ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n2)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n3)))) ∧ (∃ n7 : Nat, (n4 = ((n7 * (Nat.succ ((Nat.succ n5) * n3))) + n6)))))))))))))))) :=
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
