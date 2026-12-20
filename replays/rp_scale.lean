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
+ 11 2
= 25 4
imp 26 6
all 27
imp 28 6
imp 29 6
imp 24 30
imp 31 6
imp 32 6
imp 9 33
imp 34 6
imp 35 6
all 36
imp 37 6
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
* 127 17
+ 133 1
* 112 5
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
+ 112 5
+ 146 1
= 147 18
imp 148 89
all 149
imp 150 89
imp 151 117
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 89
all 159
imp 160 89
imp 108 161
all 162
all 163
= 7 5
imp 165 89
all 166
imp 167 89
imp 168 89
all 169
= 1 0
imp 171 89
s 1
= 5 173
imp 174 89
all 175
imp 176 89
imp 172 177
all 178
imp 104 89
= 157 5
imp 181 89
all 182
imp 183 89
imp 180 184
imp 108 185
all 186
all 187
+ 51 1
= 189 6
imp 190 89
all 191
imp 192 89
all 193
= 189 17
imp 195 89
all 196
imp 197 89
= 189 5
imp 199 89
all 200
imp 201 89
= 189 69
imp 203 89
all 204
imp 205 89
imp 202 206
imp 198 207
all 208
all 209
* 112 1
= 211 17
imp 212 89
all 213
imp 214 89
= 211 69
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
all 222
imp 161 108
all 224
all 225
= 25 69
imp 227 89
all 228
imp 229 89
imp 202 230
all 231
all 232
= 8 112
imp 234 89
all 235
imp 236 89
= 59 17
imp 238 89
all 239
imp 240 89
imp 237 241
imp 202 242
all 243
imp 121 89
imp 244 245
imp 246 89
imp 247 89
imp 202 248
imp 249 89
imp 250 89
all 251
imp 252 89
s 112
= 8 254
imp 255 89
all 256
imp 257 89
imp 258 241
imp 202 259
all 260
imp 261 245
imp 262 89
imp 263 89
imp 202 264
imp 265 89
imp 266 89
all 267
imp 268 89
imp 253 269
all 270
= 8 0
imp 272 89
all 273
imp 274 89
imp 275 241
imp 202 276
all 277
imp 108 89
imp 278 279
imp 280 89
imp 281 89
imp 202 282
imp 283 89
imp 284 89
all 285
imp 286 89
ind 253
= 59 156
imp 289 89
all 290
imp 291 89
imp 275 292
imp 202 293
all 294
imp 102 89
imp 295 296
imp 297 89
imp 298 89
imp 193 299
imp 300 89
hyp
spec 285 173 302
spec 193 1 302
mp 193 302 304
= 189 0
imp 306 89
all 307
imp 308 89
spec 169 0 302
imp 108 202
imp 198 311
all 312
spec 125 51 302
spec 313 1 314
spec 312 0 315
mp 202 316 302
mp 275 317 302
mp 309 310 318
intro 319
dne 320
intro 321
intro 322
gen 323
mp 295 302 324
spec 102 1 302
mp 102 325 326
intro 327
mp 298 305 328
intro 329
mp 301 303 330
intro 331
mp 287 288 332
s 127
= 8 334
imp 335 89
all 336
imp 337 89
imp 338 241
imp 202 339
all 340
= 128 5
imp 342 89
all 343
imp 344 89
imp 345 89
imp 341 346
imp 347 89
imp 348 89
imp 202 349
imp 350 89
imp 351 89
all 352
imp 353 89
* 5 156
= 189 355
imp 356 89
all 357
imp 358 89
* 17 254
= 59 360
imp 361 89
all 362
imp 363 89
imp 258 364
imp 202 365
all 366
= 113 355
imp 368 89
all 369
imp 370 89
imp 371 89
imp 367 372
imp 373 89
imp 374 89
imp 359 375
imp 376 89
* 1 6
spec 352 378 302
= 189 156
imp 380 89
all 381
imp 382 89
spec 209 1 302
spec 208 6 384
mp 202 385 302
spec 193 5 302
mp 383 386 387
mp 359 302 388
= 1 156
imp 390 89
= 70 112
imp 392 89
all 393
imp 394 89
= 70 135
imp 396 89
all 397
imp 398 89
imp 395 399
spec 222 1 302
spec 221 5 401
spec 400 156 402
= 8 127
imp 404 89
all 405
imp 406 89
= 59 112
imp 408 89
all 409
imp 410 89
imp 407 411
imp 202 412
spec 413 1 302
mp 202 414 302
= 7 254
imp 416 89
all 417
imp 418 89
spec 225 1 302
spec 224 17 420
spec 187 1 302
spec 186 156 422
mp 258 423 302
mp 391 424 302
mp 419 421 425
mp 237 415 426
mp 241 403 427
mp 364 302 428
intro 429
= 64 355
spec 362 5 302
* 1 17
= 433 360
= 1 5
refl 1
law 436
subst 435 1 156 302 437
* 254 1
* 1 254
= 439 440
spec 66 156 302
spec 441 5 442
subst 434 156 1 438 443
mp 431 432 444
intro 445
mp 364 302 446
intro 447
mp 391 430 448
intro 449
dne 450
intro 451
intro 452
gen 453
mp 367 302 454
= 8 355
imp 456 89
all 457
imp 458 89
= 128 17
imp 460 89
all 461
imp 462 89
imp 108 345
imp 463 464
v n5
+ 466 1
= 467 17
imp 468 89
all 469
imp 470 89
= 467 5
imp 472 89
all 473
imp 474 89
imp 108 475
imp 471 476
all 477
spec 125 17 302
spec 478 1 479
spec 465 378 480
mp 121 481 302
spec 232 1 302
spec 231 6 483
mp 383 484 387
mp 459 482 485
mp 371 455 486
intro 487
mp 374 389 488
intro 489
mp 377 379 490
intro 491
intro 492
mp 121 302 302
intro 494
intro 495
mp 246 302 496
intro 497
dne 498
mp 121 493 499
intro 500
mp 244 302 302
intro 502
intro 503
mp 246 302 504
intro 505
dne 506
mp 244 501 507
intro 508
mp 247 302 302
intro 510
intro 511
mp 249 302 512
intro 513
dne 514
mp 247 509 515
intro 516
mp 202 302 302
intro 518
intro 519
mp 249 302 520
intro 521
dne 522
mp 202 517 523
intro 524
mp 250 525 302
mp 354 302 526
intro 527
gen 528
mp 252 302 529
intro 530
dne 531
intro 532
gen 533
mp 271 333 534
gen 535
intro 536
* 17 51
+ 538 1
= 539 69
imp 540 89
all 541
imp 542 89
= 25 538
imp 544 89
all 545
imp 546 89
* 112 51
= 113 548
imp 549 89
all 550
imp 551 89
+ 548 1
= 553 5
imp 554 89
all 555
imp 556 89
imp 557 121
imp 552 558
all 465
* 5 51
spec 125 5 302
spec 560 561 562
spec 559 59 563
= 5 561
= 17 1
imp 566 121
spec 110 5 302
spec 567 561 568
= 1 538
spec 53 5 302
refl 561
law 572
subst 570 561 5 571 573
mp 565 569 574
mp 547 564 575
= 25 17
imp 577 89
all 578
imp 579 89
= 113 112
imp 581 89
all 582
imp 583 89
= 553 135
imp 585 89
all 586
imp 587 89
imp 202 588
imp 584 589
= 128 127
imp 591 89
all 592
imp 593 89
* 127 5
= 134 595
imp 596 89
all 597
imp 598 89
imp 108 599
imp 594 600
all 601
= 467 112
imp 603 89
all 604
imp 605 89
* 466 17
+ 607 1
= 608 135
imp 609 89
all 610
imp 611 89
imp 108 612
imp 606 613
all 614
all 615
spec 144 5 302
spec 616 5 617
spec 602 51 618
spec 590 1 619
spec 92 5 302
mp 580 620 621
mp 202 622 302
mp 543 576 623
intro 624
gen 625
gen 626
mp 233 537 627
intro 628
+ 17 51
+ 630 1
+ 5 51
= 631 632
imp 633 89
all 634
imp 635 89
+ 127 5
+ 637 1
= 638 18
imp 639 89
all 640
imp 641 89
imp 642 463
all 643
spec 154 5 302
spec 644 1 645
spec 152 51 646
= 157 632
imp 648 89
all 649
imp 650 89
= 631 156
imp 652 89
all 653
imp 654 89
+ 112 51
+ 656 1
= 657 254
imp 658 89
all 659
imp 660 89
+ 254 1
= 662 5
imp 663 89
all 664
imp 665 89
= 657 5
imp 667 89
all 668
imp 669 89
imp 666 670
imp 661 671
+ 1 51
+ 127 51
+ 674 1
= 675 17
imp 676 89
all 677
imp 678 89
= 675 5
imp 680 89
all 681
imp 682 89
imp 108 683
imp 679 684
all 685
spec 125 632 302
spec 686 6 687
spec 672 673 688
= 632 6
= 630 1
imp 691 670
spec 110 632 302
spec 692 6 693
+ 51 5
= 156 1
= 25 42
spec 15 5 302
spec 697 51 698
= 1 630
+ 5 0
s 701
+ 17 0
s 703
= 704 173
add0 5
law 706
refl 702
law 708
subst 705 701 5 707 709
addS 5 0
law 711
subst 691 702 6 710 712
refl 632
law 714
subst 700 632 6 713 715
subst 696 632 695 699 716
refl 6
law 718
subst 390 6 695 717 719
subst 691 695 6 720 699
mp 690 694 721
mp 655 689 722
= 7 632
imp 724 89
all 725
imp 726 89
= 662 156
imp 728 89
all 729
imp 730 89
imp 184 666
imp 731 732
+ 334 1
= 734 17
imp 735 89
all 736
imp 737 89
= 734 5
imp 739 89
all 740
imp 741 89
imp 108 742
imp 738 743
all 744
spec 125 6 302
spec 745 173 746
spec 733 673 747
mp 161 748 302
= 173 673
= 6 1
imp 751 184
spec 110 173 302
spec 752 673 753
= 1 632
spec 15 1 302
spec 14 51 756
refl 673
law 758
subst 755 673 189 757 759
= 632 1
+ 1 0
s 762
= 702 173
add0 1
law 765
refl 763
law 767
subst 764 762 1 766 768
addS 1 0
law 770
subst 761 763 173 769 771
subst 755 673 173 772 759
subst 751 673 189 757 773
subst 751 189 673 760 774
mp 750 754 775
mp 727 749 776
mp 651 723 777
mp 636 647 778
intro 779
gen 780
gen 781
mp 226 629 782
intro 783
* 127 1
* 112 17
= 785 786
imp 787 89
all 788
imp 789 89
* 112 64
= 791 69
spec 788 64 302
* 5 17
* 127 794
= 795 1
* 211 5
* 595 17
= 798 433
refl 797
law 800
subst 799 211 17 302 801
= 1 798
* 595 1
* 127 59
= 804 805
* 466 5
* 807 1
* 466 59
= 808 809
all 810
spec 86 112 302
spec 811 1 812
spec 806 5 813
subst 803 797 791 814 801
subst 796 797 69 802 815
mp 792 793 816
intro 817
mp 790 302 818
intro 819
gen 820
mp 214 302 821
intro 822
dne 823
intro 824
gen 825
gen 826
gen 827
mp 223 784 828
intro 829
* 51 51
+ 831 1
= 832 69
imp 833 89
all 834
imp 835 89
= 189 831
imp 837 89
all 838
imp 839 89
= 832 5
imp 841 89
all 842
imp 843 89
imp 844 202
imp 840 845
spec 313 831 314
spec 846 59 847
= 51 831
= 51 1
imp 850 202
spec 110 51 302
spec 851 831 852
= 1 831
spec 56 51 302
refl 831
law 856
subst 854 831 51 855 857
mp 849 853 858
mp 840 848 859
= 189 112
imp 861 89
all 862
imp 863 89
= 832 135
imp 865 89
all 866
imp 867 89
imp 202 868
imp 864 869
= 189 127
imp 871 89
all 872
imp 873 89
* 51 17
+ 875 1
= 876 595
imp 877 89
all 878
imp 879 89
imp 108 880
imp 874 881
all 882
= 876 135
imp 884 89
all 885
imp 886 89
imp 108 887
imp 864 888
all 889
all 890
spec 144 51 302
spec 891 5 892
spec 883 51 893
spec 870 1 894
mp 198 895 302
mp 202 896 302
mp 836 860 897
intro 898
intro 899
gen 900
gen 901
mp 210 830 902
intro 903
imp 97 193
spec 163 0 302
spec 905 1 906
spec 97 1 302
mp 97 907 908
gen 909
mp 194 904 910
intro 911
= 662 17
imp 913 89
all 914
imp 915 89
spec 178 1 302
mp 172 917 302
= 734 112
imp 919 89
all 920
imp 921 89
spec 920 1 302
+ 334 5
= 924 1
= 1 112
+ 127 17
= 1 927
refl 146
law 929
subst 928 146 17 302 930
refl 17
law 932
subst 926 17 146 931 933
= 924 128
= 1 17
refl 5
law 937
subst 936 5 173 302 938
+ 1 112
+ 51 940
+ 112 173
+ 127 6
= 1 943
= 943 1
+ 112 189
+ 127 695
= 947 1
+ 51 113
+ 51 637
= 950 189
+ 1 127
= 128 952
spec 15 112 302
spec 953 1 954
refl 949
law 956
subst 951 113 940 955 957
+ 127 189
+ 51 128
= 959 960
+ 466 8
+ 5 467
= 962 963
all 964
spec 34 112 302
spec 965 51 966
spec 961 1 967
subst 948 949 941 958 968
= 943 128
refl 942
law 971
subst 970 173 189 774 972
subst 945 946 941 969 973
subst 944 942 941 974 972
+ 51 112
+ 976 1
+ 51 127
+ 978 5
= 979 1
+ 978 1
= 981 960
+ 695 1
+ 51 8
= 983 984
all 985
spec 23 51 302
spec 986 112 987
spec 982 1 988
subst 980 949 941 958 989
= 924 13
= 334 1
spec 953 51 954
= 1 674
= 674 1
+ 112 0
s 996
+ 127 0
s 998
= 999 173
add0 112
law 1001
refl 997
law 1003
subst 1000 996 112 1002 1004
addS 112 0
law 1006
subst 995 997 254 1005 1007
refl 656
law 1009
subst 994 656 254 1008 1010
subst 992 656 976 993 1011
refl 662
law 1013
subst 991 254 976 1012 1014
subst 925 977 941 990 1015
subst 925 941 942 975 1016
subst 935 173 5 939 1017
subst 925 146 17 934 1018
mp 913 923 1019
intro 1020
mp 922 302 1021
intro 1022
gen 1023
mp 176 918 1024
intro 1025
dne 1026
mp 916 302 1027
intro 1028
= 112 1
= 112 113
subst 435 1 0 302 437
= 1 996
add0 17
law 1034
refl 703
law 1036
subst 1033 703 17 1035 1037
subst 1031 0 1 1032 1038
subst 1030 25 5 302 1039
mp 37 302 1040
intro 1041
dne 1042
mp 916 302 1043
intro 1044
mp 172 1029 1045
intro 1046
dne 1047
mp 916 302 1048
intro 1049
gen 1050
mp 107 302 1051
intro 1052
dne 1053
intro 1054
intro 1055
gen 1056
gen 1057
mp 188 912 1058
intro 1059
= 173 0
imp 1061 89
= 6 173
imp 1063 89
all 1064
imp 1065 89
imp 1062 1066
imp 178 1067
all 1068
= 0 0
imp 1070 89
= 0 173
imp 1072 89
all 1073
imp 1074 89
imp 1071 1075
ind 178
refl 0
law 1078
mp 1070 302 1079
intro 1080
dne 1081
intro 1082
mp 1076 1077 1083
= 173 173
spec 1064 1 302
refl 173
law 1087
mp 1085 1086 1088
intro 1089
intro 1090
intro 1091
gen 1092
mp 1069 1084 1093
mp 179 1060 1094
intro 1095
nz 1
law 1097
+ 5 173
= 1099 701
+ 1 6
= 1101 762
= 6 0
imp 1102 1103
+ 1 156
= 1105 13
= 156 5
imp 1106 1107
all 1108
spec 46 173 302
spec 1109 0 1110
spec 1104 5 1111
+ 17 6
= 1113 1
+ 156 5
= 1115 1
= 1 703
refl 701
law 1118
subst 1117 701 5 707 1119
subst 1116 5 701 1120 302
+ 51 13
= 1 1115
+ 51 17
+ 1124 5
= 1125 1
+ 51 18
= 1127 189
spec 697 1 698
refl 984
law 1130
subst 1128 8 13 1129 1131
+ 1124 1
+ 51 25
= 1133 1134
spec 986 5 987
spec 1135 1 1136
subst 1126 984 1122 1132 1137
= 1115 13
refl 7
law 1140
subst 1139 6 695 717 1141
subst 1116 983 1122 1138 1142
subst 1123 7 1122 1143 1141
+ 5 189
+ 17 695
= 1146 1
+ 17 189
= 1148 1134
+ 112 8
+ 5 113
= 1150 1151
all 1152
spec 34 5 302
spec 1153 51 1154
spec 1149 1 1155
subst 1147 984 1122 1132 1156
= 1113 25
refl 1099
law 1159
subst 1158 173 189 774 1160
subst 1114 1145 1122 1157 1161
subst 1114 1122 7 1144 1162
subst 1114 7 701 1121 1163
mp 1100 1112 1164
mp 1061 1098 1165
mp 89 302 1166
intro 1167
gen 1168
mp 167 302 1169
intro 1170
dne 1171
intro 1172
gen 1173
mp 170 1096 1174
intro 1175
spec 729 1 302
+ 254 5
= 1178 173
= 1 146
refl 25
law 1181
subst 1180 25 5 302 1182
subst 936 5 25 1183 938
= 1178 1
+ 51 42
s 25
s 146
= 1 1188
= 1188 1
+ 42 51
+ 5 112
+ 1192 51
= 1193 1
+ 1 1124
= 1145 984
spec 34 1 302
spec 33 51 1197
spec 1196 17 1198
+ 1 630
+ 5 656
= 1201 8
= 113 940
spec 15 17 302
spec 1203 51 1204
refl 1200
law 1206
subst 1202 630 1124 1205 1207
+ 1192 1
= 1209 1151
spec 23 1 302
spec 22 17 1211
spec 1210 51 1212
subst 1194 1200 1195 1208 1213
subst 1194 1195 1186 1199 1214
s 42
= 1 1193
+ 42 0
s 1218
+ 1192 0
s 1220
= 1221 173
add0 42
law 1223
refl 1219
law 1225
subst 1222 1218 42 1224 1226
addS 42 0
law 1228
subst 1194 1219 1216 1227 1229
refl 1191
law 1231
subst 1217 1191 1216 1230 1232
= 1188 173
spec 1203 1 1204
refl 1187
law 1236
subst 1234 25 42 1235 1237
subst 1190 1216 1191 1233 1238
subst 1190 1191 1186 1215 1239
subst 1189 1187 1186 1240 1237
+ 976 5
= 1242 1
+ 51 146
= 1244 189
refl 1134
law 1246
subst 1245 25 42 1235 1247
= 977 949
spec 986 17 987
spec 1249 1 1250
subst 1243 1134 1186 1248 1251
= 1178 13
= 254 1
= 1 656
= 656 1
= 997 173
refl 704
law 1258
subst 1257 703 17 1035 1259
addS 17 0
law 1261
subst 1256 704 156 1260 1262
refl 630
law 1264
subst 1255 630 156 1263 1265
subst 1254 630 1124 1205 1266
refl 157
law 1268
subst 1253 156 1124 1267 1269
subst 1185 1133 1186 1252 1270
subst 1185 1186 1187 1241 1271
subst 1179 25 5 1184 1272
mp 158 1177 1273
intro 1274
mp 731 302 1275
intro 1276
gen 1277
mp 107 302 1278
intro 1279
dne 1280
intro 1281
gen 1282
gen 1283
mp 164 1176 1284
intro 1285
spec 130 1 302
+ 113 5
= 1288 18
= 638 113
= 637 112
imp 1290 1291
+ 466 17
+ 1293 1
= 1294 8
= 1293 5
imp 1295 1296
all 1297
spec 40 113 302
spec 1298 17 1299
spec 1292 5 1300
+ 637 17
= 1302 1
+ 1 1192
+ 927 5
= 1 1305
= 1305 1
+ 17 127
+ 1308 5
= 1309 1
+ 5 940
spec 1153 1 1154
spec 32 112 1312
+ 17 637
= 1314 25
refl 1151
law 1316
subst 1315 113 940 955 1317
+ 1308 1
+ 17 128
= 1319 1320
= 147 1150
all 1322
spec 23 5 302
spec 1323 112 1324
spec 1321 1 1325
subst 1310 1151 1311 1318 1326
subst 1310 1311 1304 1313 1327
= 1305 13
spec 953 5 954
refl 147
law 1331
subst 1329 146 1192 1330 1332
subst 1307 1209 1304 1328 1333
subst 1306 147 1304 1334 1332
+ 940 5
+ 5 127
+ 1337 17
= 1338 1
+ 1 146
+ 5 927
= 1341 8
refl 1340
law 1343
subst 1342 146 1192 1330 1344
+ 1337 1
+ 5 128
= 1346 1347
spec 22 112 1211
spec 1348 5 1349
subst 1339 1340 1304 1345 1350
= 1302 42
refl 1288
law 1353
subst 1352 113 940 955 1354
subst 1303 1336 1304 1351 1355
subst 1303 1304 147 1335 1356
subst 1303 147 18 302 1357
mp 1289 1301 1358
mp 114 1287 1359
intro 1360
mp 132 302 1361
intro 1362
gen 1363
mp 150 302 1364
intro 1365
dne 1366
intro 1367
gen 1368
gen 1369
gen 1370
mp 155 1286 1371
intro 1372
* 466 112
+ 1374 1
= 1375 133
imp 1376 89
all 1377
imp 1378 89
v n6
* 1380 127
+ 1381 1
= 1382 1374
imp 1383 89
all 1384
imp 1385 89
* 5 112
+ 1387 785
+ 1374 1388
= 1389 133
spec 1384 1388 302
* 17 127
+ 1392 64
+ 1381 1393
* 1 112
= 1394 1395
+ 466 5
= 1 466
+ 1380 17
= 1 1399
refl 1397
law 1401
subst 1400 1397 127 302 1402
refl 127
law 1404
subst 1398 127 1397 1403 1405
* 1399 5
+ 1392 1407
+ 1381 1408
* 1399 1
= 1409 1410
= 1 637
refl 113
law 1413
subst 1412 113 17 302 1414
subst 926 17 113 1415 933
= 1409 1
* 1 466
* 112 466
+ 1387 1419
+ 1418 1420
+ 64 1421
* 1397 113
* 1399 637
= 1 1424
= 1424 1
+ 5 466
* 1427 940
+ 17 1380
* 1429 1337
= 1430 1
+ 64 1387
+ 1418 1419
+ 1432 1433
+ 794 1392
* 5 1380
* 127 1380
+ 1436 1437
+ 1435 1438
= 1439 1
+ 1387 1433
+ 64 1441
+ 1392 1438
+ 794 1443
+ 794 1
= 1444 1445
+ 1436 1
+ 1392 1447
+ 1392 1
+ 1436 1449
= 1448 1450
+ 1419 8
+ 1419 1
+ 5 1453
= 1452 1454
all 1455
spec 34 1387 302
spec 1456 1418 1457
spec 1451 1419 1458
refl 1442
law 1460
subst 1446 1441 1421 1459 1461
+ 1435 1
+ 794 1449
= 1463 1464
* 17 112
+ 1466 5
+ 1467 1
+ 1466 8
= 1468 1469
all 1470
spec 23 64 302
spec 1471 1387 1472
spec 1465 1433 1473
subst 1440 1442 1422 1462 1474
* 5 940
* 466 940
+ 1476 1477
* 17 1337
* 1380 1337
+ 1479 1480
= 1481 1
+ 1432 1477
+ 1435 1480
= 1484 1463
= 1480 1
* 466 1
+ 1487 1374
* 1380 5
+ 1489 1381
= 1490 1
+ 1418 1374
+ 1436 1381
= 1493 1447
* 1380 1
* 1 1380
= 1495 1496
spec 66 466 302
spec 1497 112 1498
refl 1492
law 1500
subst 1494 1374 1419 1499 1501
+ 1 1381
= 1490 1503
spec 1497 1 1498
refl 1488
law 1506
subst 1504 1487 1418 1505 1507
subst 1491 1492 1433 1502 1508
* 1380 8
+ 1489 1495
= 1510 1511
v n7
* 1513 8
* 1513 5
* 1513 1
+ 1515 1516
= 1514 1517
all 1518
spec 74 466 302
spec 1519 1 1520
spec 1512 112 1521
subst 1486 1488 1433 1509 1522
refl 1483
law 1524
subst 1485 1477 1433 1523 1525
+ 1 1480
= 1481 1527
= 1479 1
+ 59 1387
+ 69 1392
+ 1 1392
= 1531 1532
= 70 433
spec 66 5 302
spec 1534 1 1535
refl 1530
law 1537
subst 1533 59 64 1536 1538
* 112 8
+ 135 211
= 1540 1541
all 1542
spec 74 5 302
spec 1543 1 1544
spec 72 112 1545
subst 1529 1530 1432 1539 1546
refl 1478
law 1548
subst 1528 1476 1432 1547 1549
subst 1482 1483 1434 1526 1550
* 1429 1
+ 70 1495
= 1552 1553
* 146 1
+ 211 59
= 1555 1556
all 1557
spec 80 5 302
spec 1558 466 1559
spec 1554 940 1560
subst 1431 1478 1434 1551 1561
subst 1431 1434 1422 1475 1562
* 1427 113
* 1429 637
= 1565 1552
refl 1564
law 1567
subst 1566 113 940 955 1568
* 1 637
= 1424 1570
+ 1380 1
+ 1 1380
= 1572 1573
spec 15 466 302
spec 1574 5 1575
refl 1423
law 1577
subst 1571 1397 1427 1576 1578
subst 1426 1564 1428 1569 1579
subst 1426 1428 1422 1563 1580
subst 1425 1423 1422 1581 1578
+ 1418 1387
+ 64 1583
+ 1419 1584
+ 1436 1392
+ 794 1586
+ 1437 1587
= 1588 1
+ 1419 1583
+ 64 1590
+ 1437 1586
+ 794 1592
= 1593 1445
= 1592 1
+ 1419 1387
+ 1418 1596
+ 1437 1392
+ 1436 1598
= 1599 1447
+ 1437 1
+ 1 1437
= 1601 1602
spec 15 1419 302
spec 1603 1387 1604
refl 1597
law 1606
subst 1600 1596 1420 1605 1607
+ 1437 1447
+ 1436 1601
= 1609 1610
* 466 1513
+ 1612 8
+ 1612 1
+ 5 1614
= 1613 1615
all 1616
spec 34 1419 302
spec 1617 1418 1618
spec 1611 1387 1619
subst 1595 1597 1421 1608 1620
refl 1591
law 1622
subst 1594 1590 1421 1621 1623
+ 1437 1445
+ 794 1601
= 1625 1626
spec 1617 64 1618
spec 1627 1583 1628
subst 1589 1591 1422 1624 1629
* 1397 1
+ 1387 1631
+ 1419 1632
+ 1437 1408
= 1634 1601
= 1408 1
+ 64 1418
+ 1387 1637
+ 794 1436
+ 1392 1639
= 1640 1
+ 1387 1418
+ 64 1642
+ 1392 1436
+ 794 1644
= 1645 1445
= 1449 1532
spec 15 1387 302
spec 1647 1418 1648
refl 1643
law 1650
subst 1646 1642 1583 1649 1651
+ 1392 1445
= 1653 1464
spec 1456 64 1457
spec 1654 1418 1655
subst 1641 1643 1584 1652 1656
= 1408 1449
= 1407 1
* 1427 1
* 1429 5
= 1661 1
+ 59 1487
+ 69 1489
= 1664 1
+ 64 1487
+ 794 1489
= 1667 1445
refl 1666
law 1669
subst 1668 1487 1418 1505 1670
+ 1 1489
= 1664 1672
refl 1663
law 1674
subst 1673 59 64 1536 1675
subst 1665 1666 1637 1671 1676
spec 1554 1 1560
subst 1662 1663 1637 1677 1678
= 1407 64
refl 1631
law 1681
subst 1680 1397 1427 1576 1682
subst 1659 1660 1637 1679 1683
refl 1632
law 1685
subst 1658 1631 1637 1684 1686
subst 1636 1638 1584 1657 1687
refl 1633
law 1689
subst 1635 1632 1584 1688 1690
+ 1 1408
= 1409 1692
+ 1374 1632
refl 1694
law 1695
subst 1693 1374 1419 1499 1696
subst 1417 1633 1585 1691 1697
subst 1417 1585 1422 1630 1698
subst 1417 1422 1423 1582 1699
subst 1411 113 17 1416 1700
subst 1396 1397 127 1406 1701
mp 1390 1391 1702
intro 1703
mp 1386 302 1704
intro 1705
gen 1706
mp 116 302 1707
intro 1708
dne 1709
mp 1379 302 1710
intro 1711
gen 1712
mp 131 302 1713
intro 1714
dne 1715
intro 1716
intro 1717
gen 1718
gen 1719
gen 1720
gen 1721
mp 145 1373 1722
intro 1723
+ 127 8
= 1725 17
spec 604 8 302
+ 466 18
= 1728 1
= 1728 13
= 1 127
= 1 1293
refl 637
law 1733
subst 1732 637 112 302 1734
refl 112
law 1736
subst 1731 112 637 1735 1737
+ 1 1337
+ 1293 5
= 1 1740
= 1740 1
+ 17 466
+ 1743 5
= 1744 1
+ 5 952
spec 32 127 1312
+ 17 1397
= 1748 25
+ 1 466
= 467 1750
spec 15 127 302
spec 1751 1 1752
refl 1347
law 1754
subst 1749 128 952 1753 1755
+ 1743 1
+ 17 467
= 1757 1758
spec 1323 127 1324
spec 1759 1 1760
subst 1745 1347 1746 1756 1761
subst 1745 1746 1739 1747 1762
= 1740 13
spec 1751 5 1752
refl 638
law 1766
subst 1764 637 1337 1765 1767
subst 1742 1346 1739 1763 1768
subst 1741 638 1739 1769 1767
+ 127 13
+ 5 17
+ 466 1772
= 1773 1
+ 1 637
+ 5 1293
= 1776 8
refl 1775
law 1778
subst 1777 637 1337 1765 1779
+ 1380 8
+ 5 1572
= 1781 1782
all 1783
spec 34 127 302
spec 1784 1 1785
spec 964 5 1786
subst 1774 1775 1739 1780 1787
= 1728 467
refl 1725
law 1790
subst 1789 8 13 1129 1791
subst 1729 1771 1739 1788 1792
subst 1729 1739 638 1770 1793
subst 1730 637 112 1738 1794
subst 1729 113 17 1416 1795
mp 1726 1727 1796
intro 1797
mp 606 302 1798
intro 1799
gen 1800
mp 116 302 1801
intro 1802
dne 1803
mp 463 302 1804
intro 1805
gen 1806
mp 116 302 1807
intro 1808
dne 1809
intro 1810
intro 1811
gen 1812
gen 1813
gen 1814
mp 126 1724 1815
intro 1816
= 701 1
spec 106 0 302
= 703 1
subst 1820 5 1 302 707
mp 1818 1819 1821
intro 1822
intro 1823
gen 1824
gen 1825
mp 111 1817 1826
intro 1827
= 673 173
spec 100 51 302
= 1 6
subst 1831 173 189 774 1088
subst 761 189 173 1832 757
mp 1829 1830 1833
intro 1834
gen 1835
mp 103 1828 1836
intro 1837
spec 95 1 302
spec 3 1 302
mp 3 1839 1840
intro 1841
gen 1842
mp 98 1838 1843
intro 1844
= 762 1
spec 90 0 302
mp 1846 1847 766
intro 1848
gen 1849
mp 93 1845 1850
intro 1851
* 69 173
* 5 173
* 17 1854
= 1853 1855
imp 84 1856
all 1857
* 59 0
* 1 0
* 5 1860
= 1859 1861
ind 84
* 69 0
= 1864 1
= 0 1
* 5 0
* 17 0
= 1868 70
= 1 1867
mul0 1
law 1871
refl 1860
law 1873
subst 1870 1860 0 1872 1874
refl 1867
law 1876
subst 1869 0 1860 1875 1877
= 1 1868
mul0 5
law 1880
subst 1879 1867 0 1881 1877
subst 1866 1867 1861 1878 1882
mul0 59
law 1884
subst 1865 0 1861 1883 1885
mp 1862 1863 1886
* 786 6
= 1888 1
+ 82 69
* 786 5
+ 1891 786
= 1892 1
+ 83 69
* 112 69
+ 1895 786
= 1896 1
+ 59 5
* 17 1898
+ 69 17
* 112 1900
= 1901 211
* 17 6
= 1 1903
mulS 5 1
law 1905
refl 1854
law 1907
subst 1904 1854 1898 1906 1908
refl 1899
law 1910
subst 1902 1898 1854 1909 1911
= 1 1901
+ 69 1
* 112 1914
+ 1895 211
= 1915 1916
* 127 8
+ 595 785
= 1918 1919
all 1920
spec 74 17 302
spec 1921 59 1922
spec 1917 5 1923
subst 1913 1899 1894 1924 1911
subst 1897 1899 1855 1912 1925
+ 1 786
= 1892 1927
refl 1890
law 1929
subst 1928 82 83 302 1930
subst 1893 1894 1855 1926 1931
mulS 69 1
law 1933
subst 1889 1890 1855 1932 1934
intro 1935
gen 1936
mp 1858 1887 1937
gen 1938
gen 1939
mp 87 1852 1940
intro 1941
+ 112 17
* 1943 5
= 1944 1
* 1 18
* 5 1943
= 1947 1
+ 433 64
+ 1387 794
= 1950 1
+ 70 64
+ 135 794
+ 135 1
= 1953 1954
spec 66 1 302
spec 65 5 1956
refl 1952
law 1958
subst 1955 64 59 1957 1959
+ 1 794
= 1950 1961
spec 65 17 1956
refl 1949
law 1964
subst 1962 433 70 1963 1965
subst 1951 1952 77 1960 1966
* 5 113
+ 1387 59
= 1968 1969
spec 74 1 302
spec 73 17 1971
spec 1970 5 1972
subst 1948 1949 77 1967 1973
* 1943 1
* 1 1943
= 1975 1976
spec 66 18 302
spec 1977 1 1978
subst 1945 1946 77 1974 1979
gen 1980
gen 1981
gen 1982
mp 81 1942 1983
intro 1984
* 17 1099
* 17 173
+ 69 1987
= 1986 1988
imp 72 1989
all 1990
* 5 762
+ 59 1867
= 1992 1993
ind 72
* 17 701
= 1996 1
= 69 1
+ 59 0
+ 69 0
= 2000 1914
refl 1999
law 2002
subst 2001 0 1867 1882 2003
= 1 2000
add0 59
law 2006
subst 2005 1999 59 2007 2003
subst 1998 1999 1993 2004 2008
= 1996 70
refl 1992
law 2011
subst 2010 762 1 766 2012
subst 1997 59 1993 2009 2013
mp 1994 1995 2014
* 112 1113
= 2016 1
* 17 9
s 18
* 112 2019
= 2020 1
+ 68 17
* 112 18
+ 2023 112
= 2024 1
+ 71 17
+ 786 135
+ 2027 112
= 2028 1
+ 70 17
+ 69 2030
+ 135 112
+ 786 2032
+ 786 1
= 2033 2034
* 112 6
= 1 2036
mulS 17 1
law 2038
refl 1987
law 2040
subst 2037 1987 2030 2039 2041
refl 2031
law 2043
subst 2035 2030 1987 2042 2044
+ 2027 1
+ 786 1954
= 2046 2047
* 127 112
+ 2049 5
+ 2050 1
+ 2049 8
= 2051 2052
all 2053
spec 23 69 302
spec 2054 70 2055
spec 2048 17 2056
subst 2029 2031 1988 2045 2057
= 2024 940
refl 2022
law 2060
subst 2059 68 71 302 2061
subst 2025 2026 1988 2058 2062
mulS 17 8
law 2064
subst 2021 2022 1988 2063 2065
= 2016 211
addS 5 1
law 2068
refl 1986
law 2070
subst 2067 1099 9 2069 2071
subst 2017 2018 1988 2066 2072
intro 2073
gen 2074
mp 1991 2015 2075
gen 2076
gen 2077
mp 75 1985 2078
intro 2079
* 173 5
= 1854 2081
imp 65 2082
all 2083
= 1860 48
ind 65
= 1867 1
* 0 5
= 1 2088
spec 49 1 302
refl 48
law 2091
subst 2089 48 0 2090 2092
subst 2087 0 48 2093 1872
mp 2085 2086 2094
= 1903 1
= 1900 1
+ 64 5
* 6 17
= 1 2099
spec 62 1 302
spec 61 5 2101
refl 2081
law 2103
subst 2100 2081 2098 2102 2104
= 1900 42
refl 1898
law 2107
subst 2106 59 64 302 2108
subst 2097 2098 2081 2105 2109
subst 2096 1898 2081 2110 1906
intro 2111
gen 2112
mp 2084 2095 2113
gen 2114
mp 67 2080 2115
intro 2116
* 6 173
+ 1854 173
= 2118 2119
imp 61 2120
all 2121
* 173 0
+ 1860 0
= 2123 2124
ind 61
* 6 0
= 2127 1
+ 1867 0
= 1 2129
add0 1860
law 2131
refl 2124
law 2133
subst 2130 2124 1860 2132 2134
subst 1866 1860 2124 2135 1875
mul0 173
law 2137
subst 2128 0 2124 2136 2138
mp 2125 2126 2139
* 156 6
= 2141 1
+ 58 6
* 156 5
+ 2144 156
= 2145 1
+ 60 6
+ 69 5
+ 2148 156
= 2149 1
+ 60 5
s 2151
+ 2148 17
s 2153
= 2154 1
+ 1898 1
s 2156
+ 1900 5
s 2158
= 2159 1
+ 1898 173
+ 1900 6
= 2162 1101
refl 2161
law 2164
subst 2163 1898 1854 1909 2165
= 1 2162
addS 1898 1
law 2168
subst 2167 2161 2157 2169 2165
subst 2160 2161 2119 2166 2170
= 2154 173
+ 2148 1
+ 1914 5
= 2173 2174
+ 786 5
+ 2176 1
+ 2034 5
= 2177 2178
all 2179
spec 29 59 302
spec 2180 1 2181
spec 2175 5 2182
refl 2152
law 2184
subst 2172 2151 2156 2183 2185
subst 2155 2157 2119 2171 2186
addS 60 5
law 2188
subst 2150 2152 2119 2187 2189
= 2145 1105
refl 2143
law 2192
subst 2191 58 60 302 2193
subst 2146 2147 2119 2190 2194
mulS 6 1
law 2196
subst 2142 2143 2119 2195 2197
intro 2198
gen 2199
mp 2122 2140 2200
gen 2201
mp 63 2117 2202
intro 2203
* 51 173
= 2205 173
imp 56 2206
all 2207
* 51 0
= 2209 0
ind 56
mul0 51
law 2212
mp 2210 2211 2213
* 51 6
= 2215 1
+ 55 51
* 51 5
+ 2218 51
= 2219 1
+ 55 0
s 2221
+ 2218 0
s 2223
= 2224 1
s 55
s 2218
= 2227 173
refl 2226
law 2229
subst 2228 55 1 302 2230
= 2224 173
add0 55
law 2233
refl 2222
law 2235
subst 2232 2221 55 2234 2236
subst 2225 2226 173 2231 2237
addS 55 0
law 2239
subst 2220 2222 173 2238 2240
mulS 51 1
law 2242
subst 2216 2217 173 2241 2243
intro 2244
gen 2245
mp 2208 2214 2246
mp 57 2204 2247
intro 2248
= 561 1
+ 1860 1
+ 1867 5
= 2252 1
= 2252 13
refl 2251
law 2255
subst 2254 1860 0 1872 2256
subst 2253 2 1 1840 2257
mulS 1 0
law 2259
subst 2250 2251 1 2258 2260
gen 2261
mp 54 2249 2262
intro 2263
* 0 173
= 2265 0
imp 49 2266
all 2267
* 0 0
= 2269 0
ind 49
mul0 0
law 2272
mp 2270 2271 2273
* 0 6
= 2275 1
+ 48 0
+ 2088 0
= 2278 1
add0 48
law 2280
subst 2279 48 0 302 2281
mulS 0 1
law 2283
subst 2276 2277 0 2282 2284
intro 2285
gen 2286
mp 2268 2274 2287
mp 50 2264 2288
intro 2289
= 113 25
= 112 17
imp 2291 2292
= 128 8
= 127 5
imp 2294 2295
all 2296
spec 40 17 302
spec 2297 5 2298
spec 2293 1 2299
= 146 1
= 1192 1
spec 14 5 756
subst 2302 13 8 2303 302
subst 2301 42 8 2304 1235
mp 36 2300 2305
intro 2306
gen 2307
gen 2308
gen 2309
mp 47 2290 2310
intro 2311
+ 17 173
= 2313 1099
imp 2314 37
imp 38 2315
all 2316
= 701 762
imp 2318 104
ind 38
subst 1820 762 1 766 302
subst 566 701 1 2321 1120
intro 2322
mp 2319 2320 2323
= 1187 9
inj 25 8
law 2326
+ 112 6
= 2328 1
subst 2329 1099 9 2069 302
= 1 2328
addS 17 1
law 2332
refl 2313
law 2334
subst 2331 2313 1187 2333 2335
subst 1190 2313 9 2330 2336
mp 2325 2327 2337
mp 36 302 2338
intro 2339
intro 2340
gen 2341
mp 2317 2324 2342
gen 2343
gen 2344
mp 41 2312 2345
intro 2346
+ 112 18
= 2348 1
+ 1943 5
= 2350 1
+ 1772 1
+ 17 112
+ 2353 1
+ 17 113
= 2354 2355
spec 1323 17 1324
spec 2356 1 2357
= 2350 13
spec 1203 5 1204
refl 19
law 2361
subst 2359 18 1772 2360 2362
subst 2351 2352 31 2358 2363
= 1 2350
+ 1943 1
+ 112 25
= 2366 2367
= 638 1725
all 2369
spec 23 17 302
spec 2370 5 2371
spec 2368 1 2372
subst 2365 19 20 2373 2362
subst 2349 19 31 2364 2374
gen 2375
gen 2376
gen 2377
mp 35 2347 2378
intro 2379
+ 17 13
+ 146 17
= 1 2382
spec 2370 1 2371
spec 1322 5 2384
refl 26
law 2386
subst 2383 26 2381 2385 2387
= 2348 113
refl 20
law 2390
subst 2389 8 13 1129 2391
subst 2349 2381 26 2388 2392
subst 2351 20 26 2393 2373
gen 2394
gen 2395
gen 2396
mp 30 2380 2397
intro 2398
+ 18 173
+ 17 1099
= 2400 2401
imp 21 2402
all 2403
+ 8 0
+ 5 762
= 2405 2406
ind 21
+ 18 0
= 2409 1
= 18 25
= 1 701
refl 762
law 2413
subst 2412 762 1 766 2414
refl 8
law 2416
subst 2411 1 762 2415 2417
add0 8
law 2419
subst 2410 8 2406 2418 2420
mp 2407 2408 2421
+ 1943 6
= 2423 1
s 19
s 2350
= 2426 1
s 20
s 2348
= 2429 1
+ 17 9
+ 112 2019
= 2432 113
= 1 1113
subst 2434 1099 9 2069 1160
refl 2431
law 2436
subst 2433 9 1099 2435 2437
= 1 2432
addS 17 8
law 2440
subst 2439 2431 2428 2441 2437
subst 2430 2431 2401 2438 2442
= 2426 173
refl 2425
law 2445
subst 2444 19 20 302 2446
subst 2427 2428 2401 2443 2447
addS 18 1
law 2449
subst 2424 2425 2401 2448 2450
intro 2451
gen 2452
mp 2404 2422 2453
gen 2454
gen 2455
mp 24 2399 2456
intro 2457
+ 173 5
= 1099 2459
imp 14 2460
all 2461
= 762 2
ind 14
+ 0 5
= 1 2465
refl 2
law 2467
subst 2466 2 1 1840 2468
subst 1818 1 2 2469 766
mp 2463 2464 2470
= 2019 1
s 13
+ 6 17
= 1 2474
spec 11 1 302
spec 10 5 2476
refl 2459
law 2478
subst 2475 2459 2473 2477 2479
= 2019 173
refl 9
law 2482
subst 2481 8 13 302 2483
subst 2472 2473 2459 2480 2484
subst 1114 9 2459 2485 2069
intro 2486
gen 2487
mp 2462 2471 2488
gen 2489
mp 16 2458 2490
intro 2491
+ 6 173
s 1099
= 2493 2494
imp 10 2495
all 2496
+ 173 0
= 2498 763
ind 10
+ 6 0
= 2501 1
subst 1063 1 762 2415 1088
add0 173
law 2504
subst 2502 173 763 2503 2505
mp 2499 2500 2506
+ 156 6
= 2508 1
s 7
s 1115
= 2511 1
s 9
s 2019
= 2514 173
refl 2513
law 2516
subst 2515 9 1099 2435 2517
= 2511 173
refl 2510
law 2520
subst 2519 7 9 302 2521
subst 2512 2513 2494 2518 2522
addS 6 1
law 2524
subst 2509 2510 2494 2523 2525
intro 2526
gen 2527
mp 2497 2507 2528
gen 2529
mp 12 2492 2530
intro 2531
+ 0 173
= 2533 173
imp 3 2534
all 2535
+ 0 0
= 2537 0
ind 3
add0 0
law 2540
mp 2538 2539 2541
+ 0 6
= 2543 1
s 2
s 2465
= 2546 173
refl 2545
law 2548
subst 2547 2 1 302 2549
addS 0 1
law 2551
subst 2544 2545 173 2550 2552
intro 2553
gen 2554
mp 2536 2542 2555
mp 4 2532 2556"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → (((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) → ((∃ n4 : Nat, ((n3 + n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))) ∧ (∃ n3 : Nat, ((n0 + n3) = n2))))))) :=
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
