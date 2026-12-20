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
  peanis_table% "v n1
v n0
+ 0 1
z
= 2 3
bot
imp 4 5
all 6
imp 7 5
= 1 3
imp 8 9
all 10"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
v n3
+ 94 1
= 95 17
imp 96 89
all 97
imp 98 89
= 25 5
imp 100 89
all 101
imp 102 89
= 95 5
imp 104 89
all 105
imp 106 89
imp 103 107
imp 99 108
all 109
all 110
all 111
= 7 5
imp 113 89
all 114
imp 115 89
imp 116 89
all 117
= 1 0
imp 119 89
s 1
= 5 121
imp 122 89
all 123
imp 124 89
imp 120 125
all 126
= 5 1
imp 128 89
s 17
+ 130 1
= 131 5
imp 132 89
all 133
imp 134 89
imp 129 135
imp 103 136
all 137
all 138
= 8 17
imp 140 89
all 141
imp 142 89
imp 143 128
imp 103 144
all 145
all 146
= 8 0
imp 148 89
all 149
imp 150 89
hyp
spec 146 1 152
spec 145 0 153
mp 151 154 152
spec 92 1 152
mp 92 155 156
intro 157
gen 158
intro 159
= 131 17
imp 161 89
all 162
imp 163 89
spec 117 5 152
s 94
+ 166 1
= 167 17
imp 168 89
all 169
imp 170 89
= 167 5
imp 172 89
all 173
imp 174 89
imp 103 175
imp 171 176
v n4
s 178
+ 179 1
= 180 17
imp 181 89
all 182
imp 183 89
= 180 5
imp 185 89
all 186
imp 187 89
imp 103 188
imp 184 189
all 190
spec 111 6 152
spec 191 1 192
spec 177 5 193
= 17 1
imp 195 89
imp 196 175
imp 107 197
spec 138 5 152
spec 198 1 199
mp 103 200 152
mp 129 201 152
mp 135 194 202
mp 143 203 152
mp 164 165 204
intro 205
dne 206
intro 207
intro 208
gen 209
gen 210
mp 147 160 211
intro 212
spec 126 1 152
mp 120 214 152
= 180 94
imp 216 89
all 217
imp 218 89
spec 217 1 152
+ 179 5
= 221 1
+ 94 5
= 1 94
+ 178 17
= 1 225
refl 223
law 227
subst 226 223 17 152 228
refl 17
law 230
subst 224 17 223 229 231
+ 178 1
= 221 233
= 1 17
refl 5
law 236
subst 235 5 121 152 237
+ 1 94
+ 51 239
+ 94 121
+ 178 6
= 1 242
= 242 1
+ 51 1
+ 94 245
+ 51 5
+ 178 247
= 248 1
+ 51 95
+ 178 5
+ 51 251
= 252 245
+ 1 178
= 233 254
spec 15 94 152
spec 255 1 256
refl 250
law 258
subst 253 95 239 257 259
+ 178 245
+ 51 233
= 261 262
v n5
+ 264 8
+ 264 1
+ 5 266
= 265 267
all 268
spec 34 94 152
spec 269 51 270
spec 263 1 271
subst 249 250 240 260 272
= 242 233
= 6 1
+ 1 51
spec 15 1 152
spec 14 51 277
+ 5 51
= 1 279
= 279 1
+ 1 0
s 282
+ 5 0
s 284
= 285 121
add0 1
law 287
refl 283
law 289
subst 286 282 1 288 290
addS 1 0
law 292
subst 281 283 121 291 293
refl 276
law 295
subst 280 276 121 294 296
subst 275 276 245 278 297
refl 241
law 299
subst 274 121 245 298 300
subst 244 246 240 273 301
subst 243 241 240 302 300
+ 51 94
+ 304 1
+ 51 178
+ 306 5
= 307 1
+ 306 1
= 309 262
+ 247 1
+ 51 8
= 311 312
all 313
spec 23 51 152
spec 314 94 315
spec 310 1 316
subst 308 250 240 260 317
= 221 13
= 179 1
+ 94 51
spec 255 51 256
+ 178 51
= 1 323
= 323 1
+ 94 0
s 326
+ 178 0
s 328
= 329 121
add0 94
law 331
refl 327
law 333
subst 330 326 94 332 334
addS 94 0
law 336
subst 325 327 166 335 337
refl 321
law 339
subst 324 321 166 338 340
subst 320 321 304 322 341
refl 167
law 343
subst 319 166 304 342 344
subst 222 305 240 318 345
subst 222 240 241 303 346
subst 234 121 5 238 347
subst 222 223 17 232 348
mp 168 220 349
intro 350
mp 219 152 351
intro 352
gen 353
mp 124 215 354
intro 355
dne 356
mp 171 152 357
intro 358
= 94 1
= 94 95
= 1 5
refl 1
law 363
subst 362 1 0 152 364
= 1 326
+ 17 0
add0 17
law 368
refl 367
law 370
subst 366 367 17 369 371
subst 361 0 1 365 372
subst 360 25 5 152 373
mp 37 152 374
intro 375
dne 376
mp 171 152 377
intro 378
mp 120 359 379
intro 380
dne 381
mp 171 152 382
intro 383
gen 384
mp 102 152 385
intro 386
dne 387
intro 388
intro 389
gen 390
gen 391
mp 139 213 392
intro 393
= 121 0
imp 395 89
= 6 121
imp 397 89
all 398
imp 399 89
imp 396 400
imp 126 401
all 402
= 0 0
imp 404 89
= 0 121
imp 406 89
all 407
imp 408 89
imp 405 409
ind 126
refl 0
law 412
mp 404 152 413
intro 414
dne 415
intro 416
mp 410 411 417
= 121 121
spec 398 1 152
refl 121
law 421
mp 419 420 422
intro 423
intro 424
intro 425
gen 426
mp 403 418 427
mp 127 394 428
intro 429
nz 1
law 431
+ 5 121
= 433 284
+ 1 6
= 435 282
= 6 0
imp 436 437
+ 1 130
= 439 13
= 130 5
imp 440 441
all 442
spec 46 121 152
spec 443 0 444
spec 438 5 445
+ 17 6
= 447 1
+ 130 5
= 449 1
= 1 367
add0 5
law 452
refl 284
law 454
subst 451 284 5 453 455
subst 450 5 284 456 152
+ 51 13
= 1 449
+ 51 17
+ 460 5
= 461 1
+ 51 18
= 463 245
= 25 42
spec 15 5 152
spec 465 1 466
refl 312
law 468
subst 464 8 13 467 469
+ 460 1
+ 51 25
= 471 472
spec 314 5 315
spec 473 1 474
subst 462 312 458 470 475
= 449 13
= 130 1
spec 465 51 466
+ 17 51
= 1 480
= 480 1
s 367
= 483 121
refl 285
law 485
subst 484 284 5 453 486
addS 5 0
law 488
subst 482 285 6 487 489
refl 279
law 491
subst 481 279 6 490 492
subst 478 279 247 479 493
refl 7
law 495
subst 477 6 247 494 496
subst 450 311 458 476 497
subst 459 7 458 498 496
+ 5 245
+ 17 247
= 501 1
+ 17 245
= 503 472
+ 94 8
+ 5 95
= 505 506
all 507
spec 34 5 152
spec 508 51 509
spec 504 1 510
subst 502 312 458 470 511
= 447 25
refl 433
law 514
subst 513 121 245 298 515
subst 448 500 458 512 516
subst 448 458 7 499 517
subst 448 7 284 457 518
mp 434 446 519
mp 395 432 520
mp 89 152 521
intro 522
gen 523
mp 115 152 524
intro 525
dne 526
intro 527
gen 528
mp 118 430 529
intro 530
= 233 17
imp 532 89
all 533
imp 534 89
= 266 94
imp 536 89
all 537
imp 538 89
+ 178 8
= 540 17
spec 537 8 152
+ 264 18
= 543 1
= 1 251
refl 95
law 546
subst 545 95 17 152 547
subst 224 17 95 548 231
= 543 13
= 1 178
+ 264 17
= 1 552
refl 251
law 554
subst 553 251 94 152 555
refl 94
law 557
subst 551 94 251 556 558
+ 5 178
+ 1 560
+ 251 1
+ 552 5
= 1 563
= 563 1
+ 560 1
+ 17 264
+ 567 5
= 568 1
+ 5 254
spec 508 1 509
spec 32 178 571
+ 5 233
+ 264 5
+ 17 574
= 575 25
+ 1 264
= 266 577
spec 15 178 152
spec 578 1 579
refl 573
law 581
subst 576 233 254 580 582
+ 567 1
+ 17 266
= 584 585
+ 223 1
= 587 505
all 588
spec 23 5 152
spec 589 178 590
spec 586 1 591
subst 569 573 570 583 592
subst 569 570 561 572 593
= 563 13
spec 578 5 579
refl 562
law 597
subst 595 251 560 596 598
subst 565 566 561 594 599
subst 564 562 561 600 598
+ 178 13
+ 5 17
+ 264 603
= 604 1
+ 1 251
+ 5 552
= 607 8
refl 606
law 609
subst 608 251 560 596 610
v n6
+ 612 8
+ 612 1
+ 5 614
= 613 615
all 616
spec 34 178 152
spec 617 1 618
spec 268 5 619
subst 605 606 561 611 620
= 543 266
refl 540
law 623
subst 622 8 13 467 624
subst 544 602 561 621 625
subst 544 561 562 601 626
subst 550 251 94 559 627
subst 544 95 17 549 628
mp 541 542 629
intro 630
mp 539 152 631
intro 632
gen 633
mp 98 152 634
intro 635
dne 636
mp 535 152 637
intro 638
gen 639
mp 98 152 640
intro 641
dne 642
intro 643
intro 644
gen 645
gen 646
gen 647
mp 112 531 648
intro 649
spec 90 1 152
spec 3 1 152
mp 3 651 652
intro 653
gen 654
mp 93 650 655
intro 656
* 69 121
* 5 121
* 17 659
= 658 660
imp 84 661
all 662
* 59 0
* 1 0
* 5 665
= 664 666
ind 84
* 69 0
= 669 1
= 0 1
* 5 0
* 17 0
= 673 70
= 1 672
mul0 1
law 676
refl 665
law 678
subst 675 665 0 677 679
refl 672
law 681
subst 674 0 665 680 682
= 1 673
mul0 5
law 685
subst 684 672 0 686 682
subst 671 672 666 683 687
mul0 59
law 689
subst 670 0 666 688 690
mp 667 668 691
* 94 17
* 693 6
= 694 1
+ 82 69
* 693 5
+ 697 693
= 698 1
+ 83 69
* 94 69
+ 701 693
= 702 1
+ 59 5
* 17 704
+ 69 17
* 94 706
* 94 1
= 707 708
* 17 6
= 1 710
mulS 5 1
law 712
refl 659
law 714
subst 711 659 704 713 715
refl 705
law 717
subst 709 704 659 716 718
= 1 707
+ 69 1
* 94 721
+ 701 708
= 722 723
* 178 8
* 178 5
* 178 1
+ 726 727
= 725 728
all 729
spec 74 17 152
spec 730 59 731
spec 724 5 732
subst 720 705 700 733 718
subst 703 705 660 719 734
+ 1 693
= 698 736
refl 696
law 738
subst 737 82 83 152 739
subst 699 700 660 735 740
mulS 69 1
law 742
subst 695 696 660 741 743
intro 744
gen 745
mp 663 692 746
gen 747
gen 748
mp 87 657 749
intro 750
+ 94 17
* 752 5
= 753 1
* 1 18
* 5 752
= 756 1
* 1 17
+ 758 64
* 5 94
* 5 17
+ 760 761
= 762 1
+ 70 64
* 94 5
+ 765 761
+ 765 1
= 766 767
spec 66 1 152
spec 65 5 769
refl 764
law 771
subst 768 64 59 770 772
+ 1 761
= 762 774
spec 65 17 769
refl 759
law 777
subst 775 758 70 776 778
subst 763 764 77 773 779
* 5 95
+ 760 59
= 781 782
spec 74 1 152
spec 73 17 784
spec 783 5 785
subst 757 759 77 780 786
* 752 1
* 1 752
= 788 789
spec 66 18 152
spec 790 1 791
subst 754 755 77 787 792
gen 793
gen 794
gen 795
mp 81 751 796
intro 797
* 17 433
* 17 121
+ 69 800
= 799 801
imp 72 802
all 803
* 5 282
+ 59 672
= 805 806
ind 72
* 17 284
= 809 1
= 69 1
+ 59 0
+ 69 0
= 813 721
refl 812
law 815
subst 814 0 672 687 816
= 1 813
add0 59
law 819
subst 818 812 59 820 816
subst 811 812 806 817 821
= 809 70
refl 805
law 824
subst 823 282 1 288 825
subst 810 59 806 822 826
mp 807 808 827
* 94 447
= 829 1
* 17 9
s 18
* 94 832
= 833 1
+ 68 17
* 94 18
+ 836 94
= 837 1
+ 71 17
+ 693 765
+ 840 94
= 841 1
+ 70 17
+ 69 843
+ 765 94
+ 693 845
+ 693 1
= 846 847
* 94 6
= 1 849
mulS 17 1
law 851
refl 800
law 853
subst 850 800 843 852 854
refl 844
law 856
subst 848 843 800 855 857
+ 840 1
+ 693 767
= 859 860
* 178 94
+ 862 5
+ 863 1
+ 862 8
= 864 865
all 866
spec 23 69 152
spec 867 70 868
spec 861 17 869
subst 842 844 801 858 870
= 837 239
refl 835
law 873
subst 872 68 71 152 874
subst 838 839 801 871 875
mulS 17 8
law 877
subst 834 835 801 876 878
= 829 708
addS 5 1
law 881
refl 799
law 883
subst 880 433 9 882 884
subst 830 831 801 879 885
intro 886
gen 887
mp 804 828 888
gen 889
gen 890
mp 75 798 891
intro 892
* 121 5
= 659 894
imp 65 895
all 896
= 665 48
ind 65
= 672 1
* 0 5
= 1 901
spec 49 1 152
refl 48
law 904
subst 902 48 0 903 905
subst 900 0 48 906 677
mp 898 899 907
= 710 1
= 706 1
+ 64 5
* 6 17
= 1 912
spec 62 1 152
spec 61 5 914
refl 894
law 916
subst 913 894 911 915 917
= 706 42
refl 704
law 920
subst 919 59 64 152 921
subst 910 911 894 918 922
subst 909 704 894 923 713
intro 924
gen 925
mp 897 908 926
gen 927
mp 67 893 928
intro 929
* 6 121
+ 659 121
= 931 932
imp 61 933
all 934
* 121 0
+ 665 0
= 936 937
ind 61
* 6 0
= 940 1
+ 672 0
= 1 942
add0 665
law 944
refl 937
law 946
subst 943 937 665 945 947
subst 671 665 937 948 680
mul0 121
law 950
subst 941 0 937 949 951
mp 938 939 952
* 130 6
= 954 1
+ 58 6
* 130 5
+ 957 130
= 958 1
+ 60 6
+ 69 5
+ 961 130
= 962 1
+ 60 5
s 964
+ 961 17
s 966
= 967 1
+ 704 1
s 969
+ 706 5
s 971
= 972 1
+ 704 121
+ 706 6
= 975 435
refl 974
law 977
subst 976 704 659 716 978
= 1 975
addS 704 1
law 981
subst 980 974 970 982 978
subst 973 974 932 979 983
= 967 121
+ 961 1
+ 721 5
= 986 987
+ 693 5
+ 989 1
+ 847 5
= 990 991
all 992
spec 29 59 152
spec 993 1 994
spec 988 5 995
refl 965
law 997
subst 985 964 969 996 998
subst 968 970 932 984 999
addS 60 5
law 1001
subst 963 965 932 1000 1002
= 958 439
refl 956
law 1005
subst 1004 58 60 152 1006
subst 959 960 932 1003 1007
mulS 6 1
law 1009
subst 955 956 932 1008 1010
intro 1011
gen 1012
mp 935 953 1013
gen 1014
mp 63 930 1015
intro 1016
* 51 121
= 1018 121
imp 56 1019
all 1020
* 51 0
= 1022 0
ind 56
mul0 51
law 1025
mp 1023 1024 1026
* 51 6
= 1028 1
+ 55 51
* 51 5
+ 1031 51
= 1032 1
+ 55 0
s 1034
+ 1031 0
s 1036
= 1037 1
s 55
s 1031
= 1040 121
refl 1039
law 1042
subst 1041 55 1 152 1043
= 1037 121
add0 55
law 1046
refl 1035
law 1048
subst 1045 1034 55 1047 1049
subst 1038 1039 121 1044 1050
addS 55 0
law 1052
subst 1033 1035 121 1051 1053
mulS 51 1
law 1055
subst 1029 1030 121 1054 1056
intro 1057
gen 1058
mp 1021 1027 1059
mp 57 1017 1060
intro 1061
* 5 51
= 1063 1
+ 665 1
+ 672 5
= 1066 1
= 1066 13
refl 1065
law 1069
subst 1068 665 0 677 1070
subst 1067 2 1 652 1071
mulS 1 0
law 1073
subst 1064 1065 1 1072 1074
gen 1075
mp 54 1062 1076
intro 1077
* 0 121
= 1079 0
imp 49 1080
all 1081
* 0 0
= 1083 0
ind 49
mul0 0
law 1086
mp 1084 1085 1087
* 0 6
= 1089 1
+ 48 0
+ 901 0
= 1092 1
add0 48
law 1094
subst 1093 48 0 152 1095
mulS 0 1
law 1097
subst 1090 1091 0 1096 1098
intro 1099
gen 1100
mp 1082 1088 1101
mp 50 1078 1102
intro 1103
= 95 25
= 94 17
imp 1105 1106
= 233 8
= 178 5
imp 1108 1109
all 1110
spec 40 17 152
spec 1111 5 1112
spec 1107 1 1113
= 223 1
+ 5 94
= 1116 1
spec 14 5 277
subst 1117 13 8 1118 152
= 95 239
spec 15 17 152
spec 1120 1 1121
subst 1115 42 8 1119 1122
mp 36 1114 1123
intro 1124
gen 1125
gen 1126
gen 1127
mp 47 1104 1128
intro 1129
+ 17 121
= 1131 433
imp 1132 37
imp 38 1133
all 1134
= 284 282
imp 1136 128
ind 38
= 367 1
subst 1139 282 1 288 152
subst 195 284 1 1140 456
intro 1141
mp 1137 1138 1142
s 25
= 1144 9
inj 25 8
law 1146
s 223
= 1148 1
+ 94 6
= 1150 1
subst 1151 433 9 882 152
= 1 1150
addS 17 1
law 1154
refl 1131
law 1156
subst 1153 1131 1144 1155 1157
subst 1149 1131 9 1152 1158
mp 1145 1147 1159
mp 36 152 1160
intro 1161
intro 1162
gen 1163
mp 1135 1143 1164
gen 1165
gen 1166
mp 41 1130 1167
intro 1168
+ 94 18
= 1170 1
+ 752 5
= 1172 1
+ 603 1
+ 17 94
+ 1175 1
+ 17 95
= 1176 1177
spec 589 17 590
spec 1178 1 1179
= 1172 13
spec 1120 5 1121
refl 19
law 1183
subst 1181 18 603 1182 1184
subst 1173 1174 31 1180 1185
= 1 1172
+ 752 1
+ 94 25
= 1188 1189
= 562 540
all 1191
spec 23 17 152
spec 1192 5 1193
spec 1190 1 1194
subst 1187 19 20 1195 1184
subst 1171 19 31 1186 1196
gen 1197
gen 1198
gen 1199
mp 35 1169 1200
intro 1201
+ 17 13
+ 223 17
= 1 1204
spec 1192 1 1193
spec 588 5 1206
refl 26
law 1208
subst 1205 26 1203 1207 1209
= 1170 95
refl 20
law 1212
subst 1211 8 13 467 1213
subst 1171 1203 26 1210 1214
subst 1173 20 26 1215 1195
gen 1216
gen 1217
gen 1218
mp 30 1202 1219
intro 1220
+ 18 121
+ 17 433
= 1222 1223
imp 21 1224
all 1225
+ 8 0
+ 5 282
= 1227 1228
ind 21
+ 18 0
= 1231 1
= 18 25
= 1 284
refl 282
law 1235
subst 1234 282 1 288 1236
refl 8
law 1238
subst 1233 1 282 1237 1239
add0 8
law 1241
subst 1232 8 1228 1240 1242
mp 1229 1230 1243
+ 752 6
= 1245 1
s 19
s 1172
= 1248 1
s 20
s 1170
= 1251 1
+ 17 9
+ 94 832
= 1254 95
= 1 447
subst 1256 433 9 882 515
refl 1253
law 1258
subst 1255 9 433 1257 1259
= 1 1254
addS 17 8
law 1262
subst 1261 1253 1250 1263 1259
subst 1252 1253 1223 1260 1264
= 1248 121
refl 1247
law 1267
subst 1266 19 20 152 1268
subst 1249 1250 1223 1265 1269
addS 18 1
law 1271
subst 1246 1247 1223 1270 1272
intro 1273
gen 1274
mp 1226 1244 1275
gen 1276
gen 1277
mp 24 1221 1278
intro 1279
+ 121 5
= 433 1281
imp 14 1282
all 1283
= 282 2
ind 14
= 284 1
+ 0 5
= 1 1288
refl 2
law 1290
subst 1289 2 1 652 1291
subst 1287 1 2 1292 288
mp 1285 1286 1293
= 832 1
s 13
+ 6 17
= 1 1297
spec 11 1 152
spec 10 5 1299
refl 1281
law 1301
subst 1298 1281 1296 1300 1302
= 832 121
refl 9
law 1305
subst 1304 8 13 152 1306
subst 1295 1296 1281 1303 1307
subst 448 9 1281 1308 882
intro 1309
gen 1310
mp 1284 1294 1311
gen 1312
mp 16 1280 1313
intro 1314
+ 6 121
s 433
= 1316 1317
imp 10 1318
all 1319
+ 121 0
= 1321 283
ind 10
+ 6 0
= 1324 1
subst 397 1 282 1237 422
add0 121
law 1327
subst 1325 121 283 1326 1328
mp 1322 1323 1329
+ 130 6
= 1331 1
s 7
s 449
= 1334 1
s 9
s 832
= 1337 121
refl 1336
law 1339
subst 1338 9 433 1257 1340
= 1334 121
refl 1333
law 1343
subst 1342 7 9 152 1344
subst 1335 1336 1317 1341 1345
addS 6 1
law 1347
subst 1332 1333 1317 1346 1348
intro 1349
gen 1350
mp 1320 1330 1351
gen 1352
mp 12 1315 1353
intro 1354
+ 0 121
= 1356 121
imp 3 1357
all 1358
+ 0 0
= 1360 0
ind 3
add0 0
law 1363
mp 1361 1362 1364
+ 0 6
= 1366 1
s 2
s 1288
= 1369 121
refl 1368
law 1371
subst 1370 2 1 152 1372
addS 0 1
law 1374
subst 1367 1368 121 1373 1375
intro 1376
gen 1377
mp 1359 1365 1378
mp 4 1355 1379"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0))) :=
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
