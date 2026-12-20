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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 1 5
s 11
= 4 12
imp 13 7
all 14
imp 15 7
v n2
* 3 12
+ 18 1
= 17 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 16 24
imp 25 7
s 17
+ 27 3
v n6
= 28 29
imp 30 7
all 31
imp 32 7
s 5
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 5
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n7
* 5 53
s 54
+ 55 3
s 27
* 57 36
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 33 73
all 74
all 75
s 36
+ 77 3
s 43
* 79 5
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 36
= 17 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 94 7
imp 76 95
imp 96 7
imp 97 7
imp 26 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
= 28 5
imp 107 7
all 108
imp 109 7
imp 106 110
all 111
all 112
imp 10 113
all 114"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
s 51
+ 341 1
* 51 5
s 343
= 342 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 51
= 17 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 169 0
imp 358 89
all 359
imp 360 89
v n6
* 5 362
s 363
+ 364 1
s 168
* 366 112
s 367
= 365 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 363
= 127 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
imp 292 381
imp 361 382
all 383
all 384
+ 246 1
= 386 344
imp 387 89
all 388
imp 389 89
+ 349 112
= 17 391
imp 392 89
all 393
imp 394 89
imp 395 89
imp 390 396
imp 397 89
imp 398 89
imp 385 399
imp 400 89
imp 401 89
imp 357 402
imp 403 89
imp 404 89
all 405
imp 406 89
imp 407 89
all 408
imp 409 89
= 1 51
imp 410 411
all 412
all 413
* 5 225
s 415
+ 416 1
= 417 368
imp 418 89
all 419
imp 420 89
+ 373 415
= 127 422
imp 423 89
all 424
imp 425 89
imp 426 89
imp 421 427
imp 428 89
imp 292 429
imp 361 430
all 431
all 432
imp 357 89
imp 433 434
imp 435 89
imp 436 89
imp 357 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
+ 51 1
= 447 6
imp 448 89
all 449
imp 450 89
all 451
= 447 17
imp 453 89
all 454
imp 455 89
= 447 5
imp 457 89
all 458
imp 459 89
= 447 69
imp 461 89
all 462
imp 463 89
imp 460 464
imp 456 465
all 466
all 467
* 112 1
= 469 17
imp 470 89
all 471
imp 472 89
= 469 69
imp 474 89
all 475
imp 476 89
imp 473 477
all 478
all 479
all 480
imp 173 108
all 482
all 483
= 25 69
imp 485 89
all 486
imp 487 89
imp 460 488
all 489
all 490
= 8 112
imp 492 89
all 493
imp 494 89
= 59 17
imp 496 89
all 497
imp 498 89
imp 495 499
imp 460 500
all 501
imp 121 89
imp 502 503
imp 504 89
imp 505 89
imp 460 506
imp 507 89
imp 508 89
all 509
imp 510 89
all 511
all 512
= 264 17
imp 514 89
all 515
imp 516 89
imp 517 89
imp 263 518
imp 519 89
imp 520 89
all 521
imp 522 89
all 523
all 524
imp 301 292
all 526
all 527
all 528
all 529
imp 292 89
all 531
imp 532 89
all 533
all 534
all 535
imp 460 197
all 537
* 5 5
* 5 539
s 540
= 58 541
imp 542 89
all 543
imp 544 89
imp 460 545
all 546
* 112 17
* 548 59
* 148 70
= 549 550
all 551
all 552
all 553
all 554
= 447 127
imp 556 89
all 557
imp 558 89
= 8 127
imp 560 89
all 561
imp 562 89
= 59 225
imp 564 89
all 565
imp 566 89
imp 563 567
imp 460 568
all 569
= 25 112
imp 571 89
all 572
imp 573 89
* 168 225
s 575
* 576 5
* 246 225
s 578
* 579 1
s 580
= 577 581
imp 582 89
all 583
imp 584 89
imp 585 89
all 586
imp 587 89
imp 219 588
imp 574 589
imp 570 590
imp 559 591
all 592
all 593
all 594
all 595
s 70
* 5 597
+ 598 1
* 17 599
s 600
s 69
* 602 597
= 601 603
all 604
all 605
all 606
= 59 112
imp 608 89
all 609
imp 610 89
imp 204 611
imp 460 612
all 613
= 7 112
imp 615 89
all 616
imp 617 89
* 6 127
s 619
* 620 1
* 308 17
s 622
= 621 623
imp 624 89
all 625
imp 626 89
imp 618 627
all 628
imp 629 89
all 630
imp 631 89
imp 614 632
imp 456 633
all 634
all 635
s 251
+ 548 5
* 637 638
+ 17 639
* 1 638
+ 641 17
* 642 246
+ 643 5
= 640 644
all 645
all 646
all 647
all 648
* 308 1
= 650 5
imp 651 89
all 652
imp 653 89
+ 225 5
= 655 314
imp 656 89
all 657
imp 658 89
imp 659 89
imp 312 660
imp 661 89
imp 654 662
imp 321 663
all 664
all 665
all 666
all 667
all 668
= 447 112
imp 670 89
all 671
imp 672 89
= 59 127
imp 674 89
all 675
imp 676 89
imp 495 677
imp 460 678
all 679
= 5 314
imp 681 89
all 682
imp 683 89
imp 684 89
imp 312 685
imp 686 89
= 169 225
imp 688 89
all 689
imp 690 89
* 168 362
s 692
= 7 693
imp 694 89
all 695
imp 696 89
v n7
* 1 693
+ 699 5
= 698 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 697 705
imp 706 89
= 112 700
imp 708 89
all 709
imp 710 89
imp 711 89
imp 697 712
imp 713 89
imp 707 714
imp 691 715
all 716
all 717
imp 718 89
imp 687 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 495 724
imp 680 725
imp 673 726
all 727
all 728
all 729
all 730
imp 292 563
all 732
all 733
all 734
all 735
= 128 5
imp 737 89
all 738
imp 739 89
* 168 127
s 741
= 7 742
imp 743 89
all 744
imp 745 89
* 1 742
+ 747 5
= 112 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 746 753
imp 754 89
imp 707 755
imp 691 756
all 757
all 758
imp 759 89
all 760
imp 761 89
imp 740 762
imp 502 763
imp 460 764
all 765
all 766
all 767
all 768
s 231
= 386 770
imp 771 89
all 772
imp 773 89
* 1 770
+ 775 112
= 17 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 774 781
imp 782 89
= 169 362
imp 784 89
all 785
imp 786 89
* 168 698
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n8
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 292
imp 787 804
all 805
all 806
imp 807 89
imp 783 808
imp 809 89
imp 810 89
all 811
imp 812 89
imp 813 89
all 814
imp 815 89
all 816
all 817
all 818
all 819
* 168 794
s 821
= 7 822
imp 823 89
all 824
imp 825 89
v n9
* 1 822
+ 828 5
= 827 829
imp 830 89
all 831
imp 832 89
imp 833 89
imp 826 834
imp 835 89
imp 836 707
imp 691 837
all 838
all 839
= 169 112
imp 841 89
all 842
imp 843 89
= 225 748
imp 845 89
all 846
imp 847 89
imp 848 89
imp 746 849
imp 850 89
imp 851 707
imp 844 852
imp 840 853
all 854
all 855
all 856
all 857
all 858
all 859
all 860
* 5 698
s 862
+ 863 1
= 864 368
imp 865 89
all 866
imp 867 89
+ 373 862
= 127 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 868 874
imp 875 89
imp 292 876
imp 787 877
all 878
all 879
imp 783 89
imp 880 881
imp 882 89
imp 883 89
imp 357 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
imp 891 89
s 362
= 169 893
imp 894 89
all 895
imp 896 89
imp 897 877
all 898
all 899
* 112 225
s 901
+ 902 1
s 223
* 904 5
s 905
= 903 906
imp 907 89
all 908
imp 909 89
* 1 906
+ 911 901
= 17 912
imp 913 89
all 914
imp 915 89
imp 916 89
imp 910 917
imp 918 89
imp 919 89
imp 900 920
imp 921 89
imp 922 89
imp 357 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 892 931
all 932
all 933
all 934
imp 892 89
all 936
imp 937 89
all 938
all 939
= 224 112
imp 941 89
all 942
imp 943 89
s 146
+ 945 1
= 946 148
imp 947 89
all 948
imp 949 89
imp 108 950
imp 456 951
imp 944 952
all 953
all 954
all 955
all 956
= 386 906
imp 958 89
all 959
imp 960 89
+ 911 112
= 17 962
imp 963 89
all 964
imp 965 89
imp 966 89
imp 961 967
imp 968 89
imp 969 89
imp 900 970
imp 971 89
imp 972 89
imp 357 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
= 169 698
imp 982 89
all 983
imp 984 89
* 5 794
s 986
+ 987 1
= 988 368
imp 989 89
all 990
imp 991 89
+ 373 986
= 127 993
imp 994 89
all 995
imp 996 89
imp 997 89
imp 992 998
imp 999 89
imp 292 1000
imp 985 1001
all 1002
all 1003
* 226 5
s 1005
= 386 1006
imp 1007 89
all 1008
imp 1009 89
* 1 1006
+ 1011 112
= 17 1012
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
imp 1010 1017
imp 1018 89
imp 1019 89
imp 1004 1020
imp 1021 89
imp 1022 89
imp 357 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
* 1 112
= 5 1032
imp 1033 89
imp 1031 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 981 1039
all 1040
all 1041
all 1042
imp 892 460
all 1044
all 1045
imp 460 1046
all 1047
= 70 5
imp 1049 89
all 1050
imp 1051 89
imp 192 108
imp 1052 1053
all 1054
all 1055
= 224 1006
imp 1057 89
all 1058
imp 1059 89
+ 1011 127
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 1004 1069
imp 1070 89
imp 1071 89
imp 357 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1031 104
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 827
s 1087
+ 1088 1
= 1089 368
imp 1090 89
all 1091
imp 1092 89
+ 373 1087
= 127 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 292 1101
imp 787 1102
all 1103
all 1104
imp 1105 881
imp 1106 89
imp 1107 89
imp 357 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 794 362
= 169 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 225 112
s 1125
+ 1126 1
+ 362 127
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 357 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 892 1159
all 1160
all 1161
all 1162
= 169 794
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 893 5
s 1171
= 224 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 357 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 985 1102
all 1198
all 1199
imp 1200 1020
imp 1201 89
imp 1202 89
imp 357 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 1052
imp 1197 1212
imp 132 1213
all 1214
all 1215
all 1216
all 1217
all 1218
= 447 225
imp 1220 89
all 1221
imp 1222 89
imp 1211 108
imp 1197 1224
imp 132 1225
imp 1223 1226
all 1227
all 1228
all 1229
all 1230
all 1231
= 342 225
imp 1233 89
all 1234
imp 1235 89
imp 1211 186
imp 1197 1237
imp 944 1238
imp 1236 1239
all 1240
all 1241
all 1242
all 1243
all 1244
imp 892 186
all 1246
+ 366 1
= 1248 5
imp 1249 89
all 1250
imp 1251 89
imp 981 1252
all 1253
imp 1247 1254
all 1255
imp 410 460
all 1257
ind 1247
= 1 5
imp 361 877
all 1261
all 1262
imp 1263 399
imp 1264 89
imp 1265 89
imp 357 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 411
hyp
spec 413 5 1276
spec 1275 1 1277
mp 410 1278 1276
refl 1
law 1280
subst 1260 1 51 1279 1281
spec 92 51 1276
subst 460 51 1 1282 1283
intro 1284
gen 1285
mp 1258 1259 1286
imp 1031 89
all 1288
imp 1116 89
all 1290
imp 1291 89
spec 939 17 1276
spec 1292 5 1293
s 246
+ 1295 1
= 1296 17
imp 1297 89
all 1298
imp 1299 89
= 1296 6
imp 1301 89
all 1302
imp 1303 89
+ 904 1
= 1305 168
imp 1306 89
all 1307
imp 1308 89
= 1305 5
imp 1310 89
all 1311
imp 1312 89
imp 186 1313
imp 1309 1314
s 226
+ 1316 1
= 1317 17
imp 1318 89
all 1319
imp 1320 89
= 1317 5
imp 1322 89
all 1323
imp 1324 89
imp 108 1325
imp 1321 1326
all 1327
spec 125 366 1276
spec 1328 193 1329
spec 1315 5 1330
= 386 5
imp 1332 89
all 1333
imp 1334 89
= 224 5
imp 1336 89
all 1337
imp 1338 89
= 1305 6
imp 1340 89
all 1341
imp 1342 89
imp 1339 1343
spec 175 168 1276
spec 1344 1 1345
= 386 1172
imp 1347 89
all 1348
imp 1349 89
+ 1177 112
= 17 1351
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
imp 1350 1356
imp 1357 89
imp 1358 89
imp 1170 1359
imp 1360 89
imp 1361 89
imp 357 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 1339
spec 1371 1 1276
mp 1031 1372 1276
mp 1335 1346 1373
mp 1304 1331 1374
s 698
= 169 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 1001
all 1381
all 1382
* 1316 5
s 1384
= 224 1385
imp 1386 89
all 1387
imp 1388 89
* 1 1385
+ 1390 127
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1389 1396
imp 1397 89
imp 1398 89
imp 1383 1399
imp 1400 89
imp 1401 89
imp 357 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
= 386 246
imp 1411 89
all 1412
imp 1413 89
= 342 127
imp 1415 89
all 1416
imp 1417 89
= 224 223
imp 1419 89
all 1420
imp 1421 89
s 794
= 169 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 1102
all 1428
all 1429
s 893
* 1431 5
s 1432
= 386 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 112
= 17 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
imp 1430 1447
imp 1448 89
imp 1449 89
imp 357 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 186
imp 1197 1459
imp 1422 1460
imp 1236 1461
= 342 362
imp 1463 89
all 1464
imp 1465 89
+ 226 1
= 1467 226
imp 1468 89
all 1469
imp 1470 89
= 169 827
imp 1472 89
all 1473
imp 1474 89
v n10
* 5 1476
s 1477
+ 1478 1
= 1479 368
imp 1480 89
all 1481
imp 1482 89
+ 373 1477
= 127 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1483 1489
imp 1490 89
imp 292 1491
imp 1475 1492
all 1493
all 1494
* 1376 5
s 1496
= 224 1497
imp 1498 89
all 1499
imp 1500 89
* 1 1497
+ 1502 127
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1501 1508
imp 1509 89
imp 1510 89
imp 1495 1511
imp 1512 89
imp 1513 89
imp 357 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
s 827
= 169 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 1492
all 1528
all 1529
s 1376
* 1531 5
s 1532
= 386 1533
imp 1534 89
all 1535
imp 1536 89
* 1 1533
+ 1538 112
= 17 1539
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
imp 1537 1544
imp 1545 89
imp 1546 89
imp 1530 1547
imp 1548 89
imp 1549 89
imp 357 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 1558 186
imp 1522 1559
imp 1471 1560
imp 1466 1561
all 1562
= 342 698
imp 1564 89
all 1565
imp 1566 89
+ 893 1
= 1568 112
imp 1569 89
all 1570
imp 1571 89
= 169 1476
imp 1573 89
all 1574
imp 1575 89
v n11
* 5 1577
s 1578
+ 1579 1
= 1580 368
imp 1581 89
all 1582
imp 1583 89
+ 373 1578
= 127 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1584 1590
imp 1591 89
imp 292 1592
imp 1576 1593
all 1594
all 1595
* 1423 5
s 1597
= 224 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 127
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
imp 1611 89
imp 1596 1612
imp 1613 89
imp 1614 89
imp 357 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 985 1593
all 1624
all 1625
imp 1626 1020
imp 1627 89
imp 1628 89
imp 357 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 186
imp 1623 1638
imp 1572 1639
imp 1567 1640
all 1641
all 1642
= 342 794
imp 1644 89
all 1645
imp 1646 89
v n12
* 5 1648
s 1649
+ 1650 1
= 1651 368
imp 1652 89
all 1653
imp 1654 89
+ 373 1649
= 127 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1655 1661
imp 1662 89
imp 292 1663
imp 1167 1664
all 1665
all 1666
imp 1667 1186
imp 1668 89
imp 1669 89
imp 357 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 985 1664
all 1679
all 1680
imp 1681 1020
imp 1682 89
imp 1683 89
imp 357 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 186
imp 1678 1693
imp 944 1694
imp 1647 1695
all 1696
all 1697
all 1698
spec 1244 112 1276
spec 1699 17 1700
spec 1643 168 1701
spec 1563 1 1702
spec 1462 5 1703
mp 1418 1704 1276
spec 92 168 1276
mp 1414 1705 1706
mp 1031 1707 1276
mp 1410 1708 1276
mp 219 1375 1709
mp 1300 1276 1710
intro 1711
gen 1712
mp 1289 1294 1713
intro 1714
dne 1715
intro 1716
gen 1717
intro 1718
gen 1719
mp 1256 1287 1720
intro 1721
gen 1722
intro 1723
* 17 225
+ 1725 1
= 1726 5
imp 1727 89
all 1728
imp 1729 89
= 169 1725
imp 1731 89
all 1732
imp 1733 89
* 112 362
= 386 1735
imp 1736 89
all 1737
imp 1738 89
+ 1735 1
= 1740 5
imp 1741 89
all 1742
imp 1743 89
imp 1744 1335
imp 1739 1745
= 224 17
imp 1747 89
all 1748
imp 1749 89
imp 108 1339
imp 1750 1751
all 1752
* 5 127
spec 125 6 1276
spec 1753 1754 1755
spec 1746 1 1756
* 51 17
s 1758
+ 1759 1
= 1760 1725
imp 1761 89
all 1762
imp 1763 89
= 169 1759
imp 1765 89
all 1766
imp 1767 89
* 51 112
s 1769
= 386 1770
imp 1771 89
all 1772
imp 1773 89
+ 1770 1
= 1775 5
imp 1776 89
all 1777
imp 1778 89
imp 1779 1335
imp 1774 1780
spec 1753 344 1755
spec 1781 1754 1782
= 6 344
= 168 1
imp 1785 1335
spec 110 6 1276
spec 1786 344 1787
+ 51 5
= 1 1759
= 1759 1
+ 5 51
= 25 42
spec 15 5 1276
spec 1793 51 1794
+ 17 51
= 1 1796
= 1796 1
+ 5 0
s 1799
+ 17 0
s 1801
= 1802 193
add0 5
law 1804
refl 1800
law 1806
subst 1803 1799 5 1805 1807
addS 5 0
law 1809
subst 1798 1800 6 1808 1810
refl 1792
law 1812
subst 1797 1792 6 1811 1813
= 1759 193
spec 56 5 1276
refl 344
law 1817
subst 1815 343 5 1816 1818
subst 1791 6 1792 1814 1819
subst 1791 1792 1789 1795 1820
subst 1790 344 1789 1821 1818
subst 1785 1792 1789 1795 1814
subst 1785 1789 344 1822 1823
mp 1784 1788 1824
mp 1768 1783 1825
* 225 17
+ 1827 1
= 1828 1725
imp 1829 89
all 1830
imp 1831 89
= 1760 1827
imp 1833 89
all 1834
imp 1835 89
* 362 112
= 1775 1837
imp 1838 89
all 1839
imp 1840 89
+ 1837 1
= 1842 5
imp 1843 89
all 1844
imp 1845 89
imp 1846 1779
imp 1841 1847
* 51 127
s 1849
+ 1850 1
= 1851 17
imp 1852 89
all 1853
imp 1854 89
= 1851 5
imp 1856 89
all 1857
imp 1858 89
imp 108 1859
imp 1855 1860
all 1861
* 127 5
spec 125 344 1276
spec 1862 1863 1864
spec 1848 1754 1865
= 25 17
imp 1867 89
all 1868
imp 1869 89
* 362 5
= 1775 1871
imp 1872 89
all 1873
imp 1874 89
imp 121 1875
imp 673 1876
imp 1466 1877
* 698 5
= 1760 1879
imp 1880 89
all 1881
imp 1882 89
imp 108 1883
imp 456 1884
imp 1567 1885
all 1886
= 342 112
imp 1888 89
all 1889
imp 1890 89
= 1760 148
imp 1892 89
all 1893
imp 1894 89
imp 108 1895
imp 456 1896
imp 1891 1897
all 1898
all 1899
spec 956 51 1276
spec 1900 127 1901
spec 1887 5 1902
spec 1878 5 1903
mp 1236 1904 1276
= 386 1497
imp 1906 89
all 1907
imp 1908 89
+ 1502 112
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1495 1918
imp 1919 89
imp 1920 89
imp 357 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 460
imp 787 1593
all 1931
all 1932
imp 1933 881
imp 1934 89
imp 1935 89
imp 357 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 460
all 1945
spec 1047 127 1276
= 447 341
imp 1948 89
all 1949
imp 1950 89
= 342 5
imp 1952 89
all 1953
imp 1954 89
imp 1955 460
imp 1951 1956
imp 108 460
imp 456 1958
all 1959
spec 125 51 1276
spec 1960 341 1961
spec 1957 127 1962
spec 102 51 1276
mp 1951 1963 1964
mp 1236 1965 1276
mp 1223 1947 1966
spec 1946 112 1967
spec 1930 5 1968
mp 1197 1969 1276
mp 456 1905 1970
spec 92 5 1276
mp 1870 1971 1972
mp 1836 1866 1973
= 1863 1754
= 1827 1
imp 1976 1846
spec 110 1863 1276
spec 1977 1754 1978
* 225 1
* 1 225
= 1980 1981
spec 66 127 1276
spec 1982 5 1983
mp 1975 1979 1984
mp 1832 1974 1985
mp 1764 1826 1986
mp 1734 1757 1987
* 127 698
s 1989
+ 1990 1
= 1991 1433
imp 1992 89
all 1993
imp 1994 89
+ 1438 1989
= 17 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
imp 2003 89
imp 1430 2004
imp 2005 89
imp 2006 89
imp 357 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
= 447 362
imp 2016 89
all 2017
imp 2018 89
= 1467 127
imp 2020 89
all 2021
imp 2022 89
* 225 794
s 2024
+ 2025 1
= 2026 1533
imp 2027 89
all 2028
imp 2029 89
+ 1538 2024
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 1530 2039
imp 2040 89
imp 2041 89
imp 357 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 1167 1492
all 2051
all 2052
imp 2053 1359
imp 2054 89
imp 2055 89
imp 357 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 1744
imp 2050 2065
imp 2023 2066
imp 2019 2067
= 447 698
imp 2069 89
all 2070
imp 2071 89
= 1568 225
imp 2073 89
all 2074
imp 2075 89
s 1476
= 169 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 1593
all 2082
all 2083
s 1423
* 2085 5
s 2086
= 224 2087
imp 2088 89
all 2089
imp 2090 89
* 1 2087
+ 2092 127
= 17 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2091 2098
imp 2099 89
imp 2100 89
imp 2084 2101
imp 2102 89
imp 2103 89
imp 357 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 1475 1593
all 2113
all 2114
imp 2115 1918
imp 2116 89
imp 2117 89
imp 357 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 108
imp 2112 2127
imp 2076 2128
imp 2072 2129
all 2130
= 447 794
imp 2132 89
all 2133
imp 2134 89
+ 1376 1
= 2136 112
imp 2137 89
all 2138
imp 2139 89
s 1577
= 169 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 1664
all 2146
all 2147
s 1523
* 2149 5
s 2150
= 224 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 127
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2148 2165
imp 2166 89
imp 2167 89
imp 357 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 1692 108
imp 2176 2177
imp 2140 2178
imp 2135 2179
all 2180
all 2181
= 447 827
imp 2183 89
all 2184
imp 2185 89
v n13
* 5 2187
s 2188
+ 2189 1
= 2190 368
imp 2191 89
all 2192
imp 2193 89
+ 373 2188
= 127 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 292 2202
imp 1167 2203
all 2204
all 2205
imp 2206 1186
imp 2207 89
imp 2208 89
imp 357 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 985 2203
all 2218
all 2219
imp 2220 1020
imp 2221 89
imp 2222 89
imp 357 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 108
imp 2217 2232
imp 132 2233
imp 2186 2234
all 2235
all 2236
all 2237
spec 1231 127 1276
spec 2238 246 2239
spec 2182 17 2240
spec 2131 1754 2241
spec 2068 1 2242
mp 1223 2243 1966
mp 944 2244 1276
* 112 794
s 2246
+ 2247 1
= 2248 1533
imp 2249 89
all 2250
imp 2251 89
+ 1538 2246
= 17 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2252 2258
imp 2259 89
imp 2260 89
imp 1530 2261
imp 2262 89
imp 2263 89
imp 357 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 1929 2272
imp 897 1593
all 2274
all 2275
* 112 827
s 2277
+ 2278 1
= 2279 906
imp 2280 89
all 2281
imp 2282 89
+ 911 2277
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2283 2289
imp 2290 89
imp 2291 89
imp 2276 2292
imp 2293 89
imp 2294 89
imp 357 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 1944 2303
all 2304
spec 934 127 1276
spec 2305 112 2306
spec 2273 5 2307
mp 1197 2308 1276
mp 2015 2245 2309
mp 1211 2310 1276
mp 1730 1988 2311
intro 2312
intro 2313
intro 2314
intro 2315
gen 2316
gen 2317
gen 2318
gen 2319
gen 2320
mp 1245 1724 2321
intro 2322
= 469 5
imp 2324 89
all 2325
imp 2326 89
imp 192 121
imp 2327 2328
spec 1055 5 1276
spec 2329 1 2330
+ 225 1
= 2332 127
imp 2333 89
all 2334
imp 2335 89
= 1467 1497
imp 2337 89
all 2338
imp 2339 89
+ 1502 225
= 17 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
imp 2340 2346
imp 2347 89
imp 2348 89
imp 1495 2349
imp 2350 89
imp 2351 89
imp 357 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2064 2327
imp 2360 2361
imp 2336 2362
+ 362 1
= 2364 225
imp 2365 89
all 2366
imp 2367 89
imp 2126 1052
imp 1623 2369
imp 2368 2370
all 2371
+ 698 1
= 2373 112
imp 2374 89
all 2375
imp 2376 89
= 169 1577
imp 2378 89
all 2379
imp 2380 89
imp 2381 1664
all 2382
all 2383
* 1523 5
s 2385
= 224 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 127
= 17 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
imp 2399 89
imp 2384 2400
imp 2401 89
imp 2402 89
imp 357 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 1692 1052
imp 2411 2412
imp 2377 2413
all 2414
all 2415
imp 2231 1052
imp 2217 2417
imp 132 2418
all 2419
all 2420
all 2421
spec 1218 127 1276
spec 2422 112 2423
spec 2416 17 2424
spec 2372 5 2425
spec 2363 1 2426
mp 132 2427 1276
mp 1197 2428 1276
mp 1211 2429 1276
mp 1052 2331 2430
= 0 1
imp 2432 89
imp 460 2433
spec 189 0 1276
spec 2434 1 2435
imp 2064 460
mp 1223 1947 1276
spec 1946 17 2438
spec 2437 1 2439
mp 1211 2440 1276
mp 460 2436 2441
subst 1260 1 0 1276 1281
mp 2432 2442 2443
intro 2444
mp 192 2431 2445
intro 2446
intro 2447
intro 2448
intro 2449
gen 2450
gen 2451
gen 2452
gen 2453
gen 2454
mp 1232 2323 2455
intro 2456
imp 1944 89
all 2458
imp 787 1664
all 2460
all 2461
imp 2462 881
imp 2463 89
imp 2464 89
imp 357 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
spec 939 225 1276
spec 2476 1 2477
* 127 1
= 2479 112
imp 2480 89
all 2481
imp 2482 89
= 1980 5
imp 2484 89
all 2485
imp 2486 89
imp 2115 2349
imp 2488 89
imp 2489 89
imp 357 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
s 1837
+ 2499 1
= 2500 1497
imp 2501 89
all 2502
imp 2503 89
+ 1502 1837
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 2115 2513
imp 2514 89
imp 2515 89
imp 357 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 1576 1664
all 2525
all 2526
* 698 127
s 2528
+ 2529 1
= 2530 1598
imp 2531 89
all 2532
imp 2533 89
+ 1603 2528
= 17 2535
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 2534 2540
imp 2541 89
imp 2542 89
imp 2527 2543
imp 2544 89
imp 2545 89
imp 357 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
= 386 1598
imp 2555 89
all 2556
imp 2557 89
+ 1603 112
= 17 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2558 2564
imp 2565 89
imp 2566 89
imp 2527 2567
imp 2568 89
imp 2569 89
imp 357 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
= 1863 1
imp 2578 2579
imp 2554 2580
imp 2381 2203
all 2582
all 2583
imp 2584 2400
imp 2585 89
imp 2586 89
imp 357 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
= 386 2386
imp 2596 89
all 2597
imp 2598 89
+ 2391 112
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 2584 2608
imp 2609 89
imp 2610 89
imp 357 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 104
imp 2595 2620
all 2621
v n14
* 5 2623
s 2624
+ 2625 1
= 2626 368
imp 2627 89
all 2628
imp 2629 89
+ 373 2624
= 127 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
imp 292 2638
imp 985 2639
all 2640
all 2641
imp 2642 1069
imp 2643 89
imp 2644 89
imp 357 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2642 1020
imp 2654 89
imp 2655 89
imp 357 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 104
imp 2653 2665
all 2666
all 2667
spec 1085 362 1276
spec 2668 127 2669
spec 2622 469 2670
spec 2581 17 2671
imp 691 1664
all 2673
all 2674
* 246 5
s 2676
= 2530 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 2528
= 17 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
imp 2690 89
imp 2675 2691
imp 2692 89
imp 2693 89
imp 357 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
+ 1577 698
= 169 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 1664
all 2708
all 2709
* 698 112
s 2711
+ 2712 1
+ 827 225
s 2714
* 2715 5
s 2716
= 2713 2717
imp 2718 89
all 2719
imp 2720 89
* 1 2717
+ 2722 2711
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2721 2728
imp 2729 89
imp 2730 89
imp 2710 2731
imp 2732 89
imp 2733 89
imp 357 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 1692 2742
imp 787 2203
all 2744
all 2745
imp 2746 881
imp 2747 89
imp 2748 89
imp 357 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
+ 1648 362
= 169 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 2203
all 2763
all 2764
* 794 112
s 2766
+ 2767 1
+ 1476 127
s 2769
* 2770 5
s 2771
= 2768 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 2766
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 89
imp 2765 2786
imp 2787 89
imp 2788 89
imp 357 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2757 2797
all 2798
= 1568 1598
imp 2800 89
all 2801
imp 2802 89
+ 1603 362
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 1596 2812
imp 2813 89
imp 2814 89
imp 357 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2384 2608
imp 2824 89
imp 2825 89
imp 357 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 787 2639
all 2835
all 2836
imp 2837 881
imp 2838 89
imp 2839 89
imp 357 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
+ 2187 362
= 169 2849
imp 2850 89
all 2851
imp 2852 89
imp 2853 2639
all 2854
all 2855
+ 1577 127
s 2857
* 2858 5
s 2859
= 1127 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 1125
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2873 89
imp 2856 2874
imp 2875 89
imp 2876 89
imp 357 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2848 2885
all 2886
all 2887
imp 2834 2888
v n15
* 5 2890
s 2891
+ 2892 1
= 2893 368
imp 2894 89
all 2895
imp 2896 89
+ 373 2891
= 127 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2897 2903
imp 2904 89
imp 292 2905
imp 787 2906
all 2907
all 2908
imp 2909 881
imp 2910 89
imp 2911 89
imp 357 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 1121 2906
all 2921
all 2922
imp 2923 1145
imp 2924 89
imp 2925 89
imp 357 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2920 2934
all 2935
all 2936
imp 2757 2937
all 2938
spec 1162 362 1276
spec 2939 225 2940
spec 2889 112 2941
mp 2823 2942 1276
spec 2799 5 2943
spec 2743 1 2944
mp 1944 2945 1276
subst 2702 655 127 1276 2946
mp 2524 2672 2947
mp 2498 2948 1276
= 469 469
= 2479 1863
imp 2951 89
spec 2952 1 1276
refl 469
law 2954
mp 2950 2953 2955
intro 2956
subst 2487 469 17 2949 2957
mp 2483 1276 2958
intro 2959
gen 2960
mp 2459 2478 2961
intro 2962
dne 2963
mp 473 1276 2964
intro 2965
gen 2966
mp 131 1276 2967
intro 2968
dne 2969
intro 2970
intro 2971
intro 2972
gen 2973
gen 2974
gen 2975
gen 2976
gen 2977
mp 1219 2457 2978
intro 2979
imp 897 1102
all 2981
all 2982
imp 2983 970
imp 2984 89
imp 2985 89
imp 357 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
+ 794 893
= 169 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 1102
all 3000
all 3001
+ 362 223
s 3003
* 3004 5
s 3005
= 1127 3006
imp 3007 89
all 3008
imp 3009 89
* 1 3006
+ 3011 1125
= 17 3012
imp 3013 89
all 3014
imp 3015 89
imp 3016 89
imp 3010 3017
imp 3018 89
imp 3019 89
imp 3002 3020
imp 3021 89
imp 3022 89
imp 357 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 2994 3031
all 3032
imp 1158 3033
all 3034
imp 361 1001
all 3036
all 3037
imp 3038 399
imp 3039 89
imp 3040 89
imp 357 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
+ 698 0
= 169 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 1001
all 3055
all 3056
* 127 112
s 3058
+ 3059 1
+ 225 0
s 3061
* 3062 5
s 3063
= 3060 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 3058
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 89
imp 3057 3078
imp 3079 89
imp 3080 89
imp 357 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3049 3089
all 3090
ind 1158
+ 794 0
= 169 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 1102
all 3098
all 3099
+ 362 0
s 3101
* 3102 5
s 3103
= 386 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 112
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3100 3118
imp 3119 89
imp 3120 89
imp 357 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
= 1 69
= 70 17
imp 361 1102
all 3132
all 3133
imp 3134 399
imp 3135 89
imp 3136 89
imp 357 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 411
spec 413 112 1276
spec 3146 1 3147
mp 3049 3148 1276
subst 1260 1 51 3149 1281
spec 53 5 1276
subst 3131 51 1 3150 3151
refl 59
law 3153
subst 3130 59 5 3152 3154
imp 691 1102
all 3156
all 3157
= 1467 2677
imp 3159 89
all 3160
imp 3161 89
+ 2682 225
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 3170 89
imp 3158 3171
imp 3172 89
imp 3173 89
imp 357 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
+ 112 0
= 1 3183
add0 17
law 3185
refl 1801
law 3187
subst 3184 1801 17 3186 3188
subst 3182 17 1801 3189 1276
subst 3129 5 59 3155 3190
intro 3191
gen 3192
mp 3091 3092 3193
imp 985 1492
all 3195
all 3196
imp 3197 1020
imp 3198 89
imp 3199 89
imp 357 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
= 5 1981
imp 3209 89
imp 3208 3210
imp 3211 89
imp 3212 89
all 3213
imp 1380 1492
all 3215
all 3216
= 386 1385
imp 3218 89
all 3219
imp 3220 89
+ 1390 112
= 17 3222
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
imp 3221 3227
imp 3228 89
imp 3229 89
imp 3217 3230
imp 3231 89
imp 3232 89
imp 357 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 1167 1593
all 3242
all 3243
imp 3244 1359
imp 3245 89
imp 3246 89
imp 357 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
* 1 362
= 5 3256
imp 3257 89
imp 3255 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3241 3263
imp 2276 970
imp 3265 89
imp 3266 89
imp 357 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
* 1 698
= 5 3276
imp 3277 89
imp 1692 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3275 3283
all 3284
spec 1042 127 1276
spec 3285 5 3286
spec 3264 1 3287
mp 2994 3288 1276
+ 827 1376
= 169 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 1492
all 3295
all 3296
* 362 127
s 3298
+ 3299 1
+ 698 226
s 3301
* 3302 5
s 3303
= 3300 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 3298
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3297 3318
imp 3319 89
imp 3320 89
imp 357 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
+ 1476 1423
= 169 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 1593
all 3335
all 3336
s 2995
* 3338 5
s 3339
= 386 3340
imp 3341 89
all 3342
imp 3343 89
* 1 3340
+ 3345 112
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3344 3351
imp 3352 89
imp 3353 89
imp 3337 3354
imp 3355 89
imp 3356 89
imp 357 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
* 469 225
* 1863 362
= 3367 1
* 112 1981
* 127 363
= 3370 2479
= 1 17
refl 5
law 3373
subst 3372 5 1981 1276 3374
refl 3369
law 3376
subst 3371 1981 5 3375 3377
* 1 901
= 1 3370
= 3370 1
* 1032 225
* 1754 1
* 5 2479
= 3383 3384
spec 86 1 1276
spec 85 112 3386
spec 3385 225 3387
= 3367 3256
* 1 127
= 2479 3390
spec 66 112 1276
spec 3391 1 3392
refl 3366
law 3394
subst 3389 469 1032 3393 3395
= 1 3367
* 1863 1
* 127 59
= 3398 3399
* 225 5
* 3401 1
* 225 59
= 3402 3403
all 3404
spec 86 112 1276
spec 3405 1 3406
spec 3400 225 3407
subst 3397 3366 3369 3408 3395
subst 3381 3366 3382 3396 3409
subst 3381 3382 3379 3388 3410
subst 3380 3369 3379 3411 3377
subst 3368 3382 3379 3388 3396
subst 3368 3379 3369 3412 3413
subst 3368 3369 148 3378 3414
imp 691 1593
all 3416
all 3417
* 2528 827
s 3419
+ 3420 1
= 3421 2677
imp 3422 89
all 3423
imp 3424 89
+ 2682 3419
= 17 3426
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
imp 3425 3431
imp 3432 89
imp 3433 89
imp 3418 3434
imp 3435 89
imp 3436 89
imp 357 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
s 133
+ 127 168
+ 225 112
s 3448
= 3449 1
+ 17 127
+ 51 3451
+ 225 246
= 1 3453
= 3453 1
+ 51 17
+ 127 3456
+ 51 112
+ 225 3458
= 3459 1
+ 51 133
+ 51 3448
= 3462 447
+ 1 225
= 2332 3464
spec 15 127 1276
spec 3465 17 3466
refl 3461
law 3468
subst 3463 133 3451 3467 3469
+ 225 447
+ 51 2332
= 3471 3472
+ 362 8
+ 5 2364
= 3474 3475
all 3476
spec 34 127 1276
spec 3477 51 3478
spec 3473 17 3479
subst 3460 3461 3452 3470 3480
= 3453 2332
= 246 1
+ 1 112
= 113 3484
spec 15 17 1276
spec 3485 51 3486
+ 112 51
= 1 3488
= 3488 1
s 3183
= 3491 193
refl 1802
law 3493
subst 3492 1801 17 3186 3494
addS 17 0
law 3496
subst 3490 1802 168 3495 3497
refl 1796
law 3499
subst 3489 1796 168 3498 3500
subst 3483 1796 3456 3487 3501
refl 3447
law 3503
subst 3482 168 3456 3502 3504
subst 3455 3457 3452 3481 3505
subst 3454 3447 3452 3506 3504
+ 3451 51
+ 112 225
+ 3509 51
= 3510 1
+ 51 127
+ 17 3512
+ 112 447
+ 51 113
= 3514 3515
+ 127 8
+ 5 128
= 3517 3518
all 3519
spec 34 17 1276
spec 3520 51 3521
spec 3516 127 3522
+ 127 51
+ 17 3524
+ 225 51
+ 112 3526
= 3527 113
spec 3465 51 3466
refl 3525
law 3530
subst 3528 3524 3512 3529 3531
+ 3509 1
+ 112 2332
= 3533 3534
+ 127 5
+ 3536 1
= 3537 3517
all 3538
spec 23 17 1276
spec 3539 127 3540
spec 3535 51 3541
subst 3511 3525 3513 3532 3542
subst 3511 3513 3452 3523 3543
s 3451
= 1 3510
+ 3451 0
s 3547
+ 3509 0
s 3549
= 3550 193
add0 3451
law 3552
refl 3548
law 3554
subst 3551 3547 3451 3553 3555
addS 3451 0
law 3557
subst 3511 3548 3545 3556 3558
refl 3508
law 3560
subst 3546 3508 3545 3559 3561
= 3449 193
refl 3446
law 3564
subst 3563 133 3451 3467 3565
subst 3450 3545 3508 3562 3566
subst 3450 3508 3452 3544 3567
subst 3450 3452 3447 3507 3568
+ 827 698
= 169 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 1492
all 3575
all 3576
+ 698 225
s 3578
* 3579 5
s 3580
= 2500 3581
imp 3582 89
all 3583
imp 3584 89
* 1 3581
+ 3586 1837
= 17 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 89
imp 3585 3592
imp 3593 89
imp 3594 89
imp 3577 3595
imp 3596 89
imp 3597 89
imp 357 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
+ 1476 794
= 169 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 1593
all 3612
all 3613
s 1117
* 3615 5
s 3616
= 386 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 112
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3630 89
imp 3614 3631
imp 3632 89
imp 3633 89
imp 357 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
s 3607
= 169 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 1593
all 3648
all 3649
s 3615
* 3651 5
s 3652
= 2279 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 2277
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3650 3667
imp 3668 89
imp 3669 89
imp 357 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3642 3678
imp 897 1664
all 3680
all 3681
* 112 1476
s 3683
+ 3684 1
= 3685 906
imp 3686 89
all 3687
imp 3688 89
+ 911 3683
= 17 3690
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 3689 3695
imp 3696 89
imp 3697 89
imp 3682 3698
imp 3699 89
imp 3700 89
imp 357 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 2473 3709
all 3710
spec 934 225 1276
spec 3711 133 3712
spec 3679 469 3713
= 2713 3617
imp 3715 89
all 3716
imp 3717 89
+ 3622 2711
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 3614 3727
imp 3728 89
imp 3729 89
imp 357 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3255 3738
spec 3739 1 1276
mp 3208 3740 1276
mp 3606 3714 3741
subst 3445 3446 3447 3569 3742
subst 3365 3366 148 3415 3743
intro 3744
mp 3209 1276 1276
intro 3746
intro 3747
mp 3211 1276 3748
intro 3749
dne 3750
mp 3209 3745 3751
intro 3752
mp 3208 1276 1276
intro 3754
intro 3755
mp 3211 1276 3756
intro 3757
dne 3758
mp 3208 3753 3759
intro 3760
mp 3212 3761 1276
mp 3329 1276 3762
intro 3763
gen 3764
mp 3214 3289 3765
intro 3766
dne 3767
intro 3768
gen 3769
intro 3770
gen 3771
mp 3035 3194 3772
intro 3773
gen 3774
gen 3775
gen 3776
mp 1163 2980 3777
intro 3778
imp 1383 3230
imp 3780 89
imp 3781 89
imp 357 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 104
imp 1410 3791
all 3792
all 3793
imp 1084 3794
all 3795
= 224 344
imp 3797 89
all 3798
imp 3799 89
+ 349 127
= 17 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 3800 3806
imp 3807 89
imp 3808 89
imp 1263 3809
imp 3810 89
imp 3811 89
imp 357 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 1274 104
imp 3820 3821
all 3822
all 3823
ind 1084
= 17 1
imp 3049 411
spec 413 17 1276
spec 3827 1 3828
mp 1274 3829 1276
subst 1260 1 51 3830 1281
spec 3827 5 3828
mp 3820 3832 1276
subst 3826 51 1 3831 3833
intro 3834
intro 3835
gen 3836
gen 3837
mp 3824 3825 3838
= 17 3390
imp 3840 89
imp 1370 3841
imp 3842 89
imp 3843 89
all 3844
imp 1929 3210
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 1458 3850
imp 897 1492
all 3852
all 3853
imp 3854 970
imp 3855 89
imp 3856 89
imp 357 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 1637 3258
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3865 3870
all 3871
spec 1042 112 1276
spec 3872 17 3873
spec 3851 5 3874
mp 1410 3875 1276
= 17 1981
imp 3877 89
imp 1929 3878
imp 3879 89
imp 3880 89
all 3881
= 224 1433
imp 3883 89
all 3884
imp 3885 89
+ 1438 127
= 17 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3886 3892
imp 3893 89
imp 3894 89
imp 1430 3895
imp 3896 89
imp 3897 89
imp 357 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 1596 2567
imp 3907 89
imp 3908 89
imp 357 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 3258
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 1558 3922
spec 3285 112 3286
spec 3923 5 3924
mp 3906 3925 1276
= 112 17
= 127 1
* 17 362
= 3929 1
= 1 112
mp 3877 1276 1276
intro 3932
intro 3933
mp 3879 1276 3934
intro 3935
dne 3936
refl 17
law 3938
subst 3931 17 1981 3937 3939
= 3929 3256
= 1467 1598
imp 3942 89
all 3943
imp 3944 89
+ 1603 225
= 17 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3945 3951
imp 3952 89
imp 3953 89
imp 1596 3954
imp 3955 89
imp 3956 89
imp 357 3957
imp 3958 89
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3917 3826
imp 3965 3966
imp 2834 104
imp 2411 3968
all 3969
spec 3970 5 1276
spec 3967 1 3971
= 112 415
imp 3973 89
imp 1522 3974
mp 1522 1276 1276
intro 3976
intro 3977
mp 3975 1276 3978
intro 3979
dne 3980
mp 1522 3972 3981
mp 1929 1276 1276
intro 3983
intro 3984
mp 3879 1276 3985
intro 3986
dne 3987
mp 1929 3982 3988
refl 415
law 3990
subst 3941 5 1 3989 3991
subst 3930 1981 17 3940 3992
mp 3973 1276 1276
intro 3994
intro 3995
mp 3975 1276 3996
intro 3997
dne 3998
subst 3928 415 17 3993 3999
mp 3927 1276 4000
intro 4001
gen 4002
mp 3882 3926 4003
intro 4004
dne 4005
mp 37 1276 4006
intro 4007
gen 4008
mp 3845 3876 4009
intro 4010
dne 4011
intro 4012
intro 4013
gen 4014
gen 4015
intro 4016
gen 4017
mp 3796 3839 4018
gen 4019
mp 1086 3779 4020
intro 4021
+ 148 1
= 4023 17
imp 4024 89
all 4025
imp 4026 89
= 113 148
imp 4028 89
all 4029
imp 4030 89
= 128 146
imp 4032 89
all 4033
imp 4034 89
= 147 5
imp 4036 89
all 4037
imp 4038 89
imp 4039 740
imp 4035 4040
= 2332 17
imp 4042 89
all 4043
imp 4044 89
= 2332 5
imp 4046 89
all 4047
imp 4048 89
imp 108 4049
imp 4045 4050
all 4051
spec 125 17 1276
spec 4052 70 4053
spec 4041 5 4054
= 128 1863
imp 4056 89
all 4057
imp 4058 89
imp 460 4059
spec 490 17 1276
spec 4060 1 4061
imp 2433 460
imp 97 4063
spec 210 0 1276
spec 4064 1 4065
spec 97 1 1276
mp 97 4066 4067
refl 0
law 4069
subst 191 0 1 1276 4070
mp 191 1276 4071
intro 4072
mp 2433 4068 4073
mp 460 4062 4074
mp 4031 4055 4075
= 148 1
imp 4077 4039
spec 110 70 1276
spec 4078 5 4079
mp 1049 4080 1276
mp 4027 4076 4081
intro 4082
= 5 0
* 17 0
mul0 17
law 4086
= 148 469
refl 70
law 4089
subst 4088 1 0 1276 4090
subst 4077 4085 0 4087 4091
= 1 148
subst 4093 70 5 1276 4090
subst 3826 70 0 4092 4094
mp 4084 1276 4095
intro 4096
mp 192 4083 4097
mp 117 1276 4098
intro 4099
gen 4100
mp 1051 1276 4101
intro 4102
dne 4103
intro 4104
intro 4105
gen 4106
gen 4107
mp 1056 4022 4108
intro 4109
imp 981 460
all 4111
imp 1045 4112
all 4113
ind 1045
mp 1258 4115 1286
= 5 3390
imp 4117 89
imp 1370 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 3790 4123
imp 3214 89
imp 2994 4125
all 4126
spec 1042 17 1276
spec 4127 5 4128
spec 4124 1 4129
mp 981 4130 1276
mp 1033 1276 1276
intro 4132
intro 4133
mp 1035 1276 4134
intro 4135
dne 4136
subst 3372 5 1032 4137 3374
spec 467 1 1276
spec 466 112 4139
imp 1370 460
spec 4141 1 1276
mp 1031 1276 1276
intro 4143
intro 4144
mp 1035 1276 4145
intro 4146
dne 4147
mp 1031 4142 4148
mp 460 4140 4149
mp 559 4150 1276
subst 460 1032 5 4138 4151
mp 456 1276 4152
intro 4153
gen 4154
mp 1038 4131 4155
intro 4156
dne 4157
intro 4158
gen 4159
intro 4160
gen 4161
mp 4114 4116 4162
intro 4163
gen 4164
mp 1048 4110 4165
intro 4166
imp 3845 89
= 112 1981
imp 4169 89
imp 1929 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
* 226 17
s 4176
= 7 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 5
= 112 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
imp 4190 89
all 4191
= 225 285
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 283 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
all 4202
spec 535 5 1276
spec 4203 1 4204
spec 533 112 4205
= 127 3256
imp 4207 89
imp 3917 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
spec 4211 1 1276
= 127 350
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 348 4219
imp 4220 89
= 362 285
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
imp 283 4226
imp 4227 89
= 362 1094
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 1093 4233
imp 4234 89
imp 4228 4235
imp 1167 4236
all 4237
all 4238
= 169 1172
imp 4240 89
all 4241
imp 4242 89
+ 1177 17
= 127 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 4239 4252
imp 4253 89
imp 4254 89
imp 4221 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
spec 1927 17 1276
= 342 1759
imp 4262 89
all 4263
imp 4264 89
* 1 1759
+ 4266 51
= 112 4267
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
imp 4265 4272
imp 4273 89
* 366 127
s 4275
= 988 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 986
= 225 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
imp 851 4289
imp 985 4290
all 4291
all 4292
imp 4293 4191
imp 4294 89
imp 4295 89
imp 4274 4296
imp 4297 89
spec 4258 5 1276
mp 4274 1276 1276
= 386 1423
imp 4301 89
all 4302
imp 4303 89
= 7 579
imp 4305 89
all 4306
imp 4307 89
* 1 579
+ 4309 5
= 362 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4308 4315
imp 4316 89
* 1295 225
s 4318
= 1089 4319
imp 4320 89
all 4321
imp 4322 89
* 1 4319
+ 4324 1087
= 362 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4323 4330
imp 4331 89
imp 4317 4332
imp 4304 4333
* 366 362
s 4335
= 1479 4336
imp 4337 89
all 4338
imp 4339 89
* 1 4336
+ 4341 1477
= 698 4342
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
imp 4340 4347
imp 4348 89
imp 707 4349
imp 1527 4350
all 4351
spec 4352 5 1276
spec 4334 1 4353
= 2373 1376
imp 4355 89
all 4356
imp 4357 89
= 386 794
imp 4359 89
all 4360
imp 4361 89
+ 794 1
= 4363 5
imp 4364 89
all 4365
imp 4366 89
imp 4367 1335
imp 4362 4368
spec 1753 362 1755
spec 4369 893 4370
mp 985 4371 1276
spec 102 362 1276
mp 4358 4372 4373
mp 1380 4354 4374
mp 851 4375 1276
intro 4376
intro 4377
gen 4378
gen 4379
mp 4293 1276 4380
mp 4190 4381 1276
intro 4382
mp 4295 4300 4383
intro 4384
mp 4298 4299 4385
intro 4386
mp 4260 4261 4387
intro 4388
mp 1929 1276 4389
* 1316 17
s 4391
= 365 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 363
= 112 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
= 224 4392
imp 4406 89
all 4407
imp 4408 89
+ 4397 127
= 112 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
* 1431 112
s 4418
= 1467 4419
imp 4420 89
all 4421
imp 4422 89
* 1 4419
+ 4424 225
= 127 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4423 4430
imp 4431 89
= 7 4419
imp 4433 89
all 4434
imp 4435 89
+ 4424 5
= 127 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4436 4442
imp 4443 89
imp 4444 3928
imp 4432 4445
* 1531 127
s 4447
= 169 4448
imp 4449 89
all 4450
imp 4451 89
* 1 4448
+ 4453 17
= 225 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4452 4459
imp 4460 89
= 7 4448
imp 4462 89
all 4463
imp 4464 89
+ 4453 5
= 225 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 104
imp 4461 4474
all 4475
= 169 579
imp 4477 89
all 4478
imp 4479 89
+ 4309 17
= 362 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4317 104
imp 4488 4489
all 4490
all 4491
= 698 314
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 312 4497
imp 4498 89
= 698 326
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 325 4504
imp 4505 89
imp 4506 104
imp 4499 4507
all 4508
all 4509
all 4510
spec 339 17 1276
spec 4511 5 4512
spec 4492 223 4513
spec 4476 112 4514
spec 4446 1981 4515
mp 4417 4516 1276
= 1568 893
imp 4518 89
all 4519
imp 4520 89
* 893 112
s 4522
= 7 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 5
= 127 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
= 864 4419
imp 4537 89
all 4538
imp 4539 89
+ 4424 862
= 127 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4536 4548
imp 4521 4549
imp 1380 4290
all 4551
spec 4552 127 1276
spec 4550 1 4553
spec 92 223 1276
mp 1471 4554 4555
mp 4190 4556 1276
mp 4405 4517 4557
mp 4169 4390 4558
intro 4559
mp 4172 4214 4560
intro 4561
mp 4213 1276 4562
intro 4563
gen 4564
mp 4192 4206 4565
intro 4566
dne 4567
intro 4568
mp 969 1276 1276
intro 4570
intro 4571
mp 971 1276 4572
intro 4573
dne 4574
mp 969 4569 4575
intro 4576
mp 900 1276 1276
intro 4578
intro 4579
mp 971 1276 4580
intro 4581
dne 4582
mp 900 4577 4583
intro 4584
mp 972 1276 1276
intro 4586
intro 4587
mp 974 1276 4588
intro 4589
dne 4590
mp 972 4585 4591
intro 4592
mp 357 1276 1276
intro 4594
intro 4595
mp 974 1276 4596
intro 4597
dne 4598
mp 357 4593 4599
intro 4600
mp 975 4601 1276
mp 4175 1276 4602
intro 4603
gen 4604
mp 977 1276 4605
intro 4606
dne 4607
mp 4168 1276 4608
intro 4609
gen 4610
mp 980 1276 4611
intro 4612
dne 4613
intro 4614
gen 4615
gen 4616
gen 4617
mp 1043 4167 4618
intro 4619
* 223 17
+ 4621 1
= 4622 148
imp 4623 89
all 4624
imp 4625 89
= 946 4621
imp 4627 89
all 4628
imp 4629 89
* 226 112
= 1127 4631
imp 4632 89
all 4633
imp 4634 89
+ 4631 1
= 4636 5
imp 4637 89
all 4638
imp 4639 89
= 1127 5
imp 4641 89
all 4642
imp 4643 89
imp 4640 4644
imp 4635 4645
= 3300 17
imp 4647 89
all 4648
imp 4649 89
= 3300 5
imp 4651 89
all 4652
imp 4653 89
imp 108 4654
imp 4650 4655
all 4656
s 148
spec 125 4658 1276
spec 4657 2676 4659
spec 4646 70 4660
+ 146 51
+ 4662 1
= 4663 4621
imp 4664 89
all 4665
imp 4666 89
= 946 4662
imp 4668 89
all 4669
imp 4670 89
+ 1125 51
= 1127 4672
imp 4673 89
all 4674
imp 4675 89
+ 4672 1
= 4677 5
imp 4678 89
all 4679
imp 4680 89
imp 4681 4644
imp 4676 4682
+ 148 51
spec 4657 4684 4659
spec 4683 2676 4685
= 4658 4684
= 945 1
imp 4688 4644
spec 110 4658 1276
spec 4689 4684 4690
* 5 112
+ 51 4692
= 1 4662
= 4662 1
+ 4692 51
* 17 127
+ 4697 1
+ 1 4697
= 4698 4699
spec 15 4692 1276
spec 4700 51 4701
+ 1 51
= 4662 4703
spec 3391 5 3392
refl 4684
law 4706
subst 4704 148 4692 4705 4707
subst 4695 4696 4693 4702 4708
subst 4694 4684 4693 4709 4707
s 4692
+ 4697 51
= 1 4712
= 4712 1
+ 4692 0
s 4715
+ 4697 0
s 4717
= 4718 193
add0 4692
law 4720
refl 4716
law 4722
subst 4719 4715 4692 4721 4723
addS 4692 0
law 4725
subst 4714 4716 4711 4724 4726
refl 4696
law 4728
subst 4713 4696 4711 4727 4729
= 945 193
refl 4658
law 4732
subst 4731 148 4692 4705 4733
subst 4688 4711 4696 4730 4734
subst 4688 4696 4693 4702 4735
subst 4688 4693 4684 4710 4736
mp 4687 4691 4737
mp 4671 4686 4738
+ 146 17
+ 4740 1
= 4741 4621
imp 4742 89
all 4743
imp 4744 89
= 4663 4740
imp 4746 89
all 4747
imp 4748 89
+ 1125 112
= 4677 4750
imp 4751 89
all 4752
imp 4753 89
+ 4750 1
= 4755 5
imp 4756 89
all 4757
imp 4758 89
imp 4759 4681
imp 4754 4760
+ 3298 51
+ 4762 1
= 4763 17
imp 4764 89
all 4765
imp 4766 89
= 4763 5
imp 4768 89
all 4769
imp 4770 89
imp 108 4771
imp 4767 4772
all 4773
+ 148 5
spec 125 4684 1276
spec 4774 4775 4776
spec 4761 2676 4777
= 147 146
imp 4779 89
all 4780
imp 4781 89
+ 1125 1
= 4783 1125
imp 4784 89
all 4785
imp 4786 89
+ 1125 5
= 4677 4788
imp 4789 89
all 4790
imp 4791 89
imp 460 4792
imp 4787 4793
+ 3298 1
= 4795 3298
imp 4796 89
all 4797
imp 4798 89
+ 3298 17
+ 4800 1
+ 3298 5
= 4801 4802
imp 4803 89
all 4804
imp 4805 89
imp 108 4806
imp 4799 4807
all 4808
* 698 225
+ 4810 1
= 4811 112
imp 4812 89
all 4813
imp 4814 89
+ 4810 17
+ 4816 1
= 4817 135
imp 4818 89
all 4819
imp 4820 89
imp 108 4821
imp 4815 4822
all 4823
all 4824
spec 144 148 1276
spec 4825 148 4826
spec 4809 51 4827
spec 4794 5 4828
spec 92 148 1276
mp 4782 4829 4830
mp 456 4831 1276
mp 4749 4778 4832
= 4775 2676
= 4740 1
imp 4835 4759
spec 110 4775 1276
spec 4836 2676 4837
+ 5 4692
= 1 4621
= 4621 1
* 3458 5
* 3512 17
= 4843 1
+ 343 148
+ 1758 146
= 4846 1
+ 5 148
+ 17 146
= 4849 25
refl 4848
law 4851
subst 4850 148 4692 4705 4852
+ 1 146
= 4846 4854
refl 4845
law 4856
subst 4855 343 5 1816 4857
subst 4847 4848 4839 4853 4858
* 3512 1
+ 55 2479
= 4860 4861
* 1789 1
+ 55 59
= 4863 4864
all 4865
spec 80 51 1276
spec 4866 112 4867
spec 4862 5 4868
subst 4844 4845 4839 4859 4869
* 1 17
= 4621 4871
= 223 1
+ 1 127
= 128 4874
spec 15 112 1276
spec 4875 51 4876
= 1 3524
= 3524 1
+ 127 0
s 4880
= 4881 193
add0 112
law 4883
refl 3491
law 4885
subst 4882 3183 112 4884 4886
addS 112 0
law 4888
subst 4879 3491 246 4887 4889
refl 3488
law 4891
subst 4878 3488 246 4890 4892
subst 4873 3488 3458 4877 4893
refl 2676
law 4895
subst 4872 246 3458 4894 4896
subst 4841 4842 4839 4870 4897
subst 4840 2676 4839 4898 4896
+ 4692 5
spec 4700 5 4701
= 4740 42
refl 4775
law 4903
subst 4902 148 4692 4705 4904
subst 4835 4900 4839 4901 4905
subst 4835 4839 2676 4899 4906
mp 4834 4838 4907
mp 4745 4833 4908
mp 4667 4739 4909
mp 4630 4661 4910
= 4636 1863
imp 4912 89
all 4913
imp 4914 89
imp 121 4915
imp 2023 4916
* 893 17
+ 4918 1
= 4919 3401
imp 4920 89
all 4921
imp 4922 89
imp 108 4923
imp 2076 4924
all 4925
* 1376 17
+ 4927 1
= 4928 148
imp 4929 89
all 4930
imp 4931 89
imp 108 4932
imp 2140 4933
all 4934
all 4935
spec 157 246 1276
spec 4936 17 4937
spec 4926 5 4938
spec 4917 1 4939
mp 944 4940 1276
mp 108 4941 1276
mp 4626 4911 4942
intro 4943
intro 4944
intro 4945
gen 4946
gen 4947
gen 4948
gen 4949
mp 957 4620 4950
intro 4951
imp 981 89
all 4953
imp 4954 89
imp 938 4955
all 4956
imp 410 89
all 4958
imp 4959 89
ind 938
spec 4958 51 1276
spec 445 1 1276
mp 445 4962 4963
intro 4964
mp 4960 4961 4965
imp 3790 89
all 4967
imp 4968 89
spec 4967 4871 1276
s 1735
+ 4971 1
= 4972 1385
imp 4973 89
all 4974
imp 4975 89
+ 1390 1735
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 89
imp 1383 4985
imp 4986 89
imp 4987 89
imp 357 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 1031 4996
* 112 698
s 4998
+ 4999 1
= 5000 906
imp 5001 89
all 5002
imp 5003 89
+ 911 4998
= 17 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5004 5010
imp 5011 89
imp 5012 89
imp 2983 5013
imp 5014 89
imp 5015 89
imp 357 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 1116 5024
all 5025
spec 934 17 1276
spec 5026 5 5027
spec 4997 1 5028
mp 892 5029 1276
mp 931 4970 5030
intro 5031
mp 4969 1276 5032
intro 5033
gen 5034
mp 937 1276 5035
intro 5036
dne 5037
intro 5038
gen 5039
mp 4957 4966 5040
gen 5041
mp 940 4952 5042
intro 5043
* 127 362
s 5045
+ 5046 1
= 5047 1385
imp 5048 89
all 5049
imp 5050 89
+ 1390 5045
= 17 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
imp 5059 89
imp 1383 5060
imp 5061 89
imp 5062 89
imp 357 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
* 225 698
s 5072
+ 5073 1
= 5074 1433
imp 5075 89
all 5076
imp 5077 89
+ 1438 5072
= 17 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
imp 5078 5084
imp 5085 89
imp 5086 89
imp 1430 5087
imp 5088 89
imp 5089 89
imp 357 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
= 7 576
imp 5099 89
all 5100
imp 5101 89
* 1 576
+ 5103 5
= 362 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5111 292
imp 1427 5112
all 5113
all 5114
imp 5115 89
imp 5086 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 707 292
imp 1527 5124
all 5125
all 5126
imp 5127 89
imp 1546 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
= 827 796
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
imp 793 5141
imp 5142 89
imp 5143 292
imp 787 5144
all 5145
all 5146
imp 5147 89
imp 783 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
all 5156
all 5157
spec 819 5 1276
spec 5158 1 5159
spec 817 246 5160
spec 5136 4697 5161
* 362 794
s 5163
+ 5164 1
= 5165 1533
imp 5166 89
all 5167
imp 5168 89
+ 1538 5163
= 17 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5169 5175
imp 5176 89
imp 5177 89
imp 1530 5178
imp 5179 89
imp 5180 89
imp 357 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
* 698 827
s 5190
+ 5191 1
= 5192 2087
imp 5193 89
all 5194
imp 5195 89
+ 2092 5190
= 17 5197
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
imp 5196 5202
imp 5203 89
imp 5204 89
imp 2084 5205
imp 5206 89
imp 5207 89
imp 357 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
= 112 350
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 348 5221
imp 5222 89
= 225 1484
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 1483 5228
imp 5229 89
imp 4199 5230
imp 1527 5231
all 5232
all 5233
= 112 5170
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5169 5239
imp 5240 89
imp 5241 89
imp 5234 5242
imp 5243 89
imp 5244 89
imp 5223 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
spec 5214 5 1276
spec 5248 1 1276
= 342 1770
imp 5253 89
all 5254
imp 5255 89
* 1 1770
+ 5257 51
= 127 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
= 447 893
imp 5266 89
all 5267
imp 5268 89
= 447 1376
imp 5270 89
all 5271
imp 5272 89
= 7 1850
imp 5274 89
all 5275
imp 5276 89
* 1 1850
+ 5278 5
= 225 5279
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 5277 5284
imp 5285 89
= 7 1759
imp 5287 89
all 5288
imp 5289 89
+ 4266 5
= 112 5291
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 5290 5296
imp 5297 89
imp 5286 5298
imp 5273 5299
spec 5114 0 1276
spec 5300 51 5301
spec 451 225 1276
mp 5269 5302 5303
mp 5265 5304 1276
mp 357 1276 5305
= 5 698
imp 5307 89
* 366 225
s 5309
= 1089 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 1087
= 362 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
= 1248 1423
imp 5324 89
all 5325
imp 5326 89
= 1296 1523
imp 5328 89
all 5329
imp 5330 89
* 1295 362
s 5332
= 7 5333
imp 5334 89
all 5335
imp 5336 89
* 1 5333
+ 5338 5
= 698 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5337 5344
imp 5345 89
* 1295 127
s 5347
= 7 5348
imp 5349 89
all 5350
imp 5351 89
* 1 5348
+ 5353 5
= 225 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5352 5359
imp 5360 89
imp 5346 5361
imp 5331 5362
* 1 794
imp 803 5111
imp 2081 5365
all 5366
spec 5367 6 1276
spec 5363 5364 5368
imp 1335 1304
spec 175 6 1276
spec 5370 698 5371
mp 1167 5372 1276
mp 5327 5369 5373
= 386 827
imp 5375 89
all 5376
imp 5377 89
* 246 362
s 5379
= 7 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 5
= 698 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
= 1479 5333
imp 5394 89
all 5395
imp 5396 89
+ 5338 1477
= 698 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5397 5403
imp 5404 89
imp 5393 5405
imp 5378 5406
* 366 698
s 5408
= 1580 5409
imp 5410 89
all 5411
imp 5412 89
* 1 5409
+ 5414 1578
= 794 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5413 5420
imp 5421 89
imp 803 5422
imp 1576 5423
all 5424
spec 5425 5 1276
spec 5407 1 5426
mp 1167 5427 1276
all 5367
imp 2145 837
all 5430
all 5431
= 386 1523
imp 5433 89
all 5434
imp 5435 89
imp 333 5393
imp 5436 5437
imp 5432 5438
s 1648
= 169 5440
imp 5441 89
all 5442
imp 5443 89
* 168 827
s 5445
= 7 5446
imp 5447 89
all 5448
imp 5449 89
* 1 5446
+ 5451 5
= 1476 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
imp 5459 803
imp 5444 5460
all 5461
all 5462
imp 5111 803
imp 2081 5464
imp 5463 5465
all 5466
* 168 1476
s 5468
= 7 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 5
= 1577 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5482 836
imp 691 5483
all 5484
all 5485
imp 707 836
imp 844 5487
imp 5486 5488
all 5489
all 5490
* 168 1577
s 5492
= 7 5493
imp 5494 89
all 5495
imp 5496 89
* 1 5493
+ 5498 5
= 1648 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5497 5504
imp 5505 89
= 1476 700
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 697 5511
imp 5512 89
imp 5506 5513
imp 691 5514
all 5515
all 5516
= 794 748
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
imp 746 5522
imp 5523 89
imp 5524 5459
imp 844 5525
imp 5517 5526
all 5527
all 5528
all 5529
* 168 1648
s 5531
= 7 5532
imp 5533 89
all 5534
imp 5535 89
* 1 5532
+ 5537 5
= 2187 5538
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 5536 5543
imp 5544 89
imp 5545 707
imp 691 5546
all 5547
all 5548
imp 851 5482
imp 844 5550
imp 5549 5551
all 5552
all 5553
all 5554
all 5555
= 2623 829
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 826 5561
imp 5562 89
imp 5563 707
imp 691 5564
all 5565
all 5566
= 1648 700
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 697 5572
imp 5573 89
imp 851 5574
imp 844 5575
imp 5567 5576
all 5577
all 5578
all 5579
all 5580
all 5581
spec 860 225 1276
spec 5582 127 5583
spec 5556 112 5584
spec 5530 17 5585
spec 5491 1376 5586
spec 5467 5 5587
spec 5439 1 5588
mp 5429 5589 1276
mp 1427 5590 1276
mp 292 5591 1276
mp 5111 5428 5592
mp 5323 5374 5593
intro 5594
= 25 794
imp 5596 89
all 5597
imp 5598 89
imp 3826 89
imp 5600 1335
imp 121 5601
spec 210 5 1276
spec 5602 698 5603
= 386 6
imp 5605 89
all 5606
imp 5607 89
imp 5608 121
spec 483 5 1276
spec 5609 698 5610
mp 1427 5611 1276
mp 5599 5604 5612
mp 5308 5613 1276
mp 1167 5595 5614
mp 1101 1276 5615
intro 5616
* 17 1476
s 5618
+ 5619 1
s 6
* 5621 127
s 5622
= 5620 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 5618
= 225 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
subst 3372 5 698 1276 3374
* 2149 127
s 5638
= 1479 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 1477
= 225 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
* 1423 112
s 5653
= 7 5654
imp 5655 89
all 5656
imp 5657 89
* 1 5654
+ 5659 5
= 127 5660
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
imp 5658 5665
imp 5666 89
= 2136 5654
imp 5668 89
all 5669
imp 5670 89
+ 5659 698
= 127 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5671 5677
imp 5678 89
+ 1423 1
* 1523 127
s 5681
= 5680 5682
imp 5683 89
all 5684
imp 5685 89
* 1 5682
+ 5687 794
= 225 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5686 5693
imp 5694 89
= 7 5682
imp 5696 89
all 5697
imp 5698 89
+ 5687 5
= 225 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5699 5705
imp 5706 89
= 698 1
imp 5707 5708
imp 5695 5709
* 2077 225
s 5711
= 169 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 17
= 362 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
= 7 5712
imp 5726 89
all 5727
imp 5728 89
+ 5717 5
= 362 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5729 5735
imp 5736 89
imp 5737 104
imp 5725 5738
all 5739
= 169 5380
imp 5741 89
all 5742
imp 5743 89
+ 5385 17
= 698 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5393 104
imp 5752 5753
all 5754
all 5755
= 794 314
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 312 5761
imp 5762 89
= 794 326
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 325 5768
imp 5769 89
imp 5770 104
imp 5763 5771
all 5772
all 5773
all 5774
spec 339 112 1276
spec 5775 17 5776
spec 5756 698 5777
spec 5740 362 5778
spec 5710 1 5779
* 1423 225
s 5781
= 2136 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 698
= 362 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
= 5680 1423
imp 5796 89
all 5797
imp 5798 89
+ 1523 1
= 5800 1523
imp 5801 89
all 5802
imp 5803 89
* 1523 362
s 5805
= 7 5806
imp 5807 89
all 5808
imp 5809 89
* 1 5806
+ 5811 5
= 698 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5810 5817
imp 5818 89
imp 5819 5707
imp 5804 5820
spec 5367 698 1276
spec 5821 362 5822
spec 92 1376 1276
mp 5799 5823 5824
mp 5795 5825 1276
mp 5679 5780 5826
= 169 620
imp 5828 89
all 5829
imp 5830 89
* 1 620
+ 5832 17
= 225 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
subst 5840 5 698 1276 1276
mp 5667 5827 5841
subst 5652 362 1 5842 1276
subst 5636 698 5 5637 5843
mp 1101 1276 5844
intro 5845
mp 5308 5617 5846
intro 5847
dne 5848
intro 5849
intro 5850
gen 5851
gen 5852
mp 1430 1276 5853
mp 5086 5854 1276
intro 5855
mp 5089 5306 5856
intro 5857
mp 5092 5252 5858
intro 5859
mp 5250 5251 5860
intro 5861
intro 5862
mp 5115 1276 1276
intro 5864
intro 5865
mp 5117 1276 5866
intro 5867
dne 5868
mp 5115 5863 5869
intro 5870
mp 5086 1276 1276
intro 5872
intro 5873
mp 5117 1276 5874
intro 5875
dne 5876
mp 5086 5871 5877
intro 5878
mp 5118 5879 1276
mp 5216 1276 5880
intro 5881
gen 5882
mp 5120 1276 5883
intro 5884
dne 5885
mp 5189 1276 5886
intro 5887
gen 5888
mp 5123 5162 5889
intro 5890
dne 5891
intro 5892
mp 783 1276 1276
intro 5894
intro 5895
mp 882 1276 5896
intro 5897
dne 5898
mp 783 5893 5899
intro 5900
mp 880 1276 1276
intro 5902
intro 5903
mp 882 1276 5904
intro 5905
dne 5906
mp 880 5901 5907
intro 5908
mp 883 1276 1276
intro 5910
intro 5911
mp 885 1276 5912
intro 5913
dne 5914
mp 883 5909 5915
intro 5916
mp 885 1276 4596
intro 5918
dne 5919
mp 357 5917 5920
intro 5921
mp 886 5922 1276
mp 5098 1276 5923
intro 5924
gen 5925
mp 888 1276 5926
intro 5927
dne 5928
mp 5071 1276 5929
intro 5930
gen 5931
mp 891 1276 5932
intro 5933
dne 5934
intro 5935
gen 5936
gen 5937
gen 5938
mp 935 5044 5939
intro 5940
* 246 698
s 5942
= 7 5943
imp 5944 89
all 5945
imp 5946 89
* 1 5943
+ 5948 5
= 794 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5947 5954
imp 5955 89
imp 5956 89
all 5957
imp 836 89
all 5959
imp 5960 89
= 1476 285
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 283 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
all 5971
spec 535 362 1276
spec 5972 225 5973
spec 5961 5 5974
= 169 5943
imp 5976 89
all 5977
imp 5978 89
+ 5948 17
= 794 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5979 5985
imp 5986 89
* 223 794
s 5988
= 7 5989
imp 5990 89
all 5991
imp 5992 89
* 1 5989
+ 5994 5
= 827 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5993 6000
imp 6001 89
* 223 362
s 6003
= 169 6004
imp 6005 89
all 6006
imp 6007 89
* 1 6004
+ 6009 17
= 698 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
imp 6008 6015
imp 6016 89
= 7 6004
imp 6018 89
all 6019
imp 6020 89
+ 6009 5
= 698 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
imp 6029 104
imp 6017 6030
* 226 698
s 6032
= 169 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 17
= 794 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
= 7 6033
imp 6047 89
all 6048
imp 6049 89
+ 6038 5
= 794 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 104
imp 6046 6059
all 6060
* 246 794
s 6062
= 169 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 17
= 827 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
= 7 6063
imp 6077 89
all 6078
imp 6079 89
+ 6068 5
= 827 6081
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 6080 6086
imp 6087 89
imp 6088 104
imp 6076 6089
all 6090
all 6091
= 1476 314
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 312 6097
imp 6098 89
= 1476 326
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
imp 325 6104
imp 6105 89
imp 6106 104
imp 6099 6107
all 6108
all 6109
all 6110
spec 339 225 1276
spec 6111 127 6112
spec 6092 17 6113
spec 6061 1 6114
spec 6031 5 6115
= 386 127
imp 6117 89
all 6118
imp 6119 89
= 224 225
imp 6121 89
all 6122
imp 6123 89
imp 6002 6029
imp 6124 6125
imp 787 5460
all 6127
spec 6128 17 1276
spec 6126 1 6129
mp 6120 6130 1276
mp 5956 6131 1276
mp 4317 6116 6132
mp 4488 6133 1276
subst 6002 1 5 6134 1276
mp 5987 1276 6135
intro 6136
gen 6137
mp 5958 5975 6138
intro 6139
dne 6140
intro 6141
intro 6142
intro 6143
gen 6144
gen 6145
gen 6146
gen 6147
gen 6148
gen 6149
gen 6150
mp 861 5941 6151
intro 6152
imp 563 499
imp 460 6154
all 6155
+ 225 17
+ 6157 1
= 6158 5
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 6156 6163
imp 6164 89
imp 6165 89
imp 460 6166
imp 6167 89
imp 6168 89
all 6169
+ 362 112
+ 6171 1
= 6172 5
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 502 6177
imp 6178 89
imp 6179 89
imp 460 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
spec 512 113 1276
spec 6185 5 6186
imp 836 292
imp 985 6188
all 6189
all 6190
imp 6191 89
imp 1068 6192
imp 6193 89
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 803 755
imp 787 6201
all 6202
all 6203
imp 6204 89
all 6205
= 8 225
imp 6207 89
all 6208
imp 6209 89
imp 6210 499
imp 460 6211
all 6212
= 2364 5
imp 6214 89
all 6215
imp 6216 89
imp 836 755
imp 985 6218
all 6219
all 6220
imp 6221 89
all 6222
imp 6223 89
imp 6217 6224
imp 6213 6225
imp 460 6226
= 2373 5
imp 6228 89
all 6229
imp 6230 89
imp 5459 755
imp 691 6232
all 6233
all 6234
imp 6235 89
all 6236
imp 6237 89
imp 6231 6238
imp 502 6239
imp 460 6240
all 6241
= 1577 700
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 697 6247
imp 6248 89
imp 6249 755
imp 691 6250
all 6251
all 6252
imp 6253 89
all 6254
imp 6255 89
imp 4367 6256
imp 502 6257
imp 460 6258
all 6259
all 6260
spec 768 127 1276
spec 6261 112 6262
spec 6242 17 6263
spec 6227 1 6264
mp 460 6265 1276
mp 6156 6266 1276
= 2332 6157
imp 6268 89
all 6269
imp 6270 89
= 2364 6171
imp 6272 89
all 6273
imp 6274 89
imp 6176 6217
imp 6275 6276
= 2373 17
imp 6278 89
all 6279
imp 6280 89
imp 108 6231
imp 6281 6282
all 6283
spec 125 127 1276
spec 6284 3536 6285
spec 6277 1 6286
= 3536 3536
spec 6269 5 1276
refl 3536
law 6290
mp 6288 6289 6291
intro 6292
mp 6271 6287 6293
mp 6162 6294 1276
mp 4049 6267 6295
= 1467 1172
imp 6297 89
all 6298
imp 6299 89
+ 1177 225
= 17 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
imp 5459 292
imp 1167 6309
all 6310
all 6311
imp 6312 89
imp 6308 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
s 4631
= 224 6322
imp 6323 89
all 6324
imp 6325 89
* 1 6322
+ 6327 127
= 5 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
= 127 5104
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 5102 6340
imp 6341 89
= 112 5104
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 5102 6347
imp 6348 89
imp 6342 6349
imp 985 6350
all 6351
all 6352
imp 6353 89
imp 6335 6354
imp 6355 89
imp 6356 89
all 6357
imp 6210 611
imp 460 6359
all 6360
= 8 362
imp 6362 89
all 6363
imp 6364 89
imp 6365 677
imp 460 6366
all 6367
* 893 127
s 6369
= 169 6370
imp 6371 89
all 6372
imp 6373 89
* 1 6370
+ 6375 17
= 5 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6374 6381
imp 6382 89
= 225 700
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 697 6388
imp 6389 89
imp 6390 714
imp 1167 6391
all 6392
all 6393
imp 6394 89
imp 6383 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 495 6400
imp 6368 6401
imp 673 6402
imp 495 567
imp 460 6404
all 6405
= 5 4481
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 4480 6411
imp 6412 89
= 362 796
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 793 6418
imp 6419 89
= 112 796
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
imp 793 6425
imp 6426 89
imp 6420 6427
imp 691 6428
all 6429
all 6430
imp 6431 89
imp 6413 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 563 6437
imp 6406 6438
imp 559 6439
all 6440
spec 730 1 1276
spec 729 5 6442
spec 6441 112 6443
spec 6403 17 6444
mp 456 6445 1276
mp 6361 6446 1276
= 6172 17
imp 6448 89
all 6449
imp 6450 89
= 113 6171
imp 6452 89
all 6453
imp 6454 89
+ 698 127
= 128 6456
imp 6457 89
all 6458
imp 6459 89
+ 6456 1
= 6461 5
imp 6462 89
all 6463
imp 6464 89
imp 6465 740
imp 6460 6466
spec 4052 6157 4053
spec 6467 5 6468
+ 17 225
= 6470 6157
spec 6453 225 1276
spec 3485 225 3486
mp 6471 6472 6473
intro 6474
mp 6455 6469 6475
mp 6451 6476 1276
mp 117 6447 6477
= 1568 1497
imp 6479 89
all 6480
imp 6481 89
+ 1502 362
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6482 6488
imp 6489 89
imp 5482 292
imp 1475 6491
all 6492
all 6493
imp 6494 89
imp 6490 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
spec 6501 1 1276
imp 836 6349
imp 985 6505
all 6506
all 6507
imp 6508 89
imp 6335 6509
imp 6510 89
spec 6316 17 1276
mp 6335 1276 1276
= 225 5386
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 5384 6518
imp 6519 89
= 127 5386
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 5384 6525
imp 6526 89
imp 6520 6527
imp 4362 6528
= 225 796
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 793 6534
imp 6535 89
imp 6420 6536
imp 1475 6537
all 6538
spec 6539 5 1276
spec 6529 1 6540
mp 985 6541 1276
* 246 827
s 6543
= 7 6544
imp 6545 89
all 6546
imp 6547 89
* 1 6544
+ 6549 5
= 1476 6550
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6548 6555
imp 6556 89
imp 6557 6520
imp 4362 6558
imp 5482 6420
imp 1475 6560
all 6561
spec 6562 5 1276
spec 6559 1 6563
mp 985 6564 1276
mp 836 6565 1276
mp 6342 6542 6566
intro 6567
intro 6568
gen 6569
gen 6570
mp 6508 6513 6571
intro 6572
mp 6511 6512 6573
intro 6574
mp 6318 6504 6575
intro 6576
intro 6577
mp 6353 1276 1276
intro 6579
intro 6580
mp 6355 1276 6581
intro 6582
dne 6583
mp 6353 6578 6584
intro 6585
intro 6513
intro 6587
mp 6355 1276 6588
intro 6589
dne 6590
mp 6335 6586 6591
intro 6592
mp 6356 6593 1276
mp 6503 1276 6594
intro 6595
gen 6596
mp 6358 6478 6597
intro 6598
dne 6599
mp 6321 1276 6600
intro 6601
gen 6602
mp 6206 6296 6603
intro 6604
dne 6605
intro 6606
mp 6162 1276 1276
intro 6608
intro 6609
mp 6164 1276 6610
intro 6611
dne 6612
mp 6162 6607 6613
intro 6614
mp 6156 1276 1276
intro 6616
intro 6617
mp 6164 1276 6618
intro 6619
dne 6620
mp 6156 6615 6621
intro 6622
mp 6165 1276 1276
intro 6624
intro 6625
mp 6167 1276 6626
intro 6627
dne 6628
mp 6165 6623 6629
intro 6630
mp 460 1276 1276
intro 6632
intro 6633
mp 6167 1276 6634
intro 6635
dne 6636
mp 460 6631 6637
intro 6638
mp 6168 6639 1276
mp 6200 1276 6640
intro 6641
gen 6642
mp 6170 6187 6643
intro 6644
dne 6645
gen 6646
gen 6647
gen 6648
gen 6649
mp 820 6153 6650
intro 6651
= 169 127
imp 6653 89
all 6654
imp 6655 89
imp 803 6349
imp 6656 6657
all 6658
all 6659
imp 6660 89
all 6661
imp 6662 89
imp 495 6663
all 6664
spec 6664 5 1276
mp 1870 6666 1972
intro 6667
= 169 223
imp 6669 89
all 6670
imp 6671 89
imp 6672 6657
all 6673
all 6674
imp 6675 89
all 6676
imp 6677 89
imp 618 6678
imp 6664 6679
all 6680
= 2 17
imp 6682 89
all 6683
imp 6684 89
imp 361 756
all 6686
all 6687
imp 6688 89
all 6689
imp 6690 89
imp 6685 6691
ind 6664
= 0 285
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 283 6698
imp 6699 89
imp 5111 6700
imp 361 6701
all 6702
all 6703
spec 6689 0 1276
= 169 17
imp 6706 89
all 6707
imp 6708 89
spec 181 5 1276
= 386 0
imp 6711 89
all 6712
imp 6713 89
imp 97 1335
imp 6714 6715
spec 1753 0 1755
spec 6716 5 6717
mp 361 6718 1276
spec 97 5 1276
mp 6685 6719 6720
mp 6709 6710 6721
intro 6722
dne 6723
intro 6724
intro 6725
gen 6726
gen 6727
mp 6704 6705 6728
intro 6729
intro 6730
mp 6692 6693 6731
mp 495 1276 1276
= 169 226
imp 6734 89
all 6735
imp 6736 89
imp 836 714
imp 6737 6738
all 6739
all 6740
imp 6741 89
all 6742
imp 6743 89
imp 5393 89
all 6745
imp 803 89
all 6747
imp 6748 89
= 827 285
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 283 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
all 6759
spec 535 225 1276
spec 6760 127 6761
spec 6749 5 6762
imp 5459 6427
imp 897 6764
all 6765
all 6766
imp 6767 89
all 6768
imp 6769 89
* 223 225
s 6771
= 169 6772
imp 6773 89
all 6774
imp 6775 89
* 1 6772
+ 6777 17
= 5 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6776 6783
imp 6784 89
imp 6536 6427
imp 787 6786
all 6787
all 6788
imp 6789 89
imp 6785 6790
imp 6791 89
imp 6792 89
all 6793
= 59 362
imp 6795 89
all 6796
imp 6797 89
imp 6210 6798
imp 460 6799
all 6800
* 226 362
s 6802
= 169 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 17
= 5 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
= 362 829
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 826 6821
imp 6822 89
= 112 829
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
imp 826 6828
imp 6829 89
imp 6823 6830
imp 985 6831
all 6832
all 6833
imp 6834 89
imp 6816 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6210 6840
imp 6801 6841
imp 1223 6842
= 59 698
imp 6844 89
all 6845
imp 6846 89
imp 495 6847
imp 460 6848
all 6849
= 5 5980
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 5979 6855
imp 6856 89
= 698 5452
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 5450 6862
imp 6863 89
= 112 5452
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 5450 6869
imp 6870 89
imp 6864 6871
imp 691 6872
all 6873
all 6874
imp 6875 89
imp 6857 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6365 6881
imp 6850 6882
imp 2019 6883
all 6884
= 794 700
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 697 6890
imp 6891 89
imp 6892 714
imp 691 6893
all 6894
all 6895
imp 6896 89
imp 687 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 495 6902
imp 680 6903
imp 673 6904
all 6905
all 6906
spec 730 5 1276
spec 6907 112 6908
spec 6885 17 6909
spec 6843 1 6910
mp 559 6911 1276
= 8 698
imp 6913 89
all 6914
imp 6915 89
imp 6916 6798
imp 460 6917
spec 6918 1 1276
mp 460 6919 1276
= 128 362
imp 6921 89
all 6922
imp 6923 89
= 25 225
imp 6925 89
all 6926
imp 6927 89
imp 4049 108
imp 6928 6929
spec 125 1 1276
spec 124 112 6931
spec 6930 225 6932
mp 563 6933 1276
mp 6924 6934 1276
mp 6365 6920 6935
intro 6936
intro 6937
gen 6938
mp 570 6912 6939
= 2373 127
imp 6941 89
all 6942
imp 6943 89
imp 4367 108
imp 5599 6945
spec 124 362 6931
spec 6946 112 6947
* 223 698
s 6949
= 7 6950
imp 6951 89
all 6952
imp 6953 89
* 1 6950
+ 6955 5
= 794 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6954 6961
imp 6962 89
= 8 794
imp 6964 89
all 6965
imp 6966 89
imp 6963 6967
= 8 827
imp 6969 89
all 6970
imp 6971 89
imp 836 6972
all 6973
= 8 1476
imp 6975 89
all 6976
imp 6977 89
imp 5968 6978
all 6979
all 6980
spec 735 362 1276
spec 6981 225 6982
spec 6974 17 6983
spec 6968 1 6984
mp 5393 6985 1276
mp 6916 6948 6986
mp 6944 6987 1276
mp 563 6940 6988
imp 5482 6830
imp 1380 6990
all 6991
all 6992
imp 6993 89
all 6994
imp 6995 89
spec 6994 1 1276
= 5 225
imp 6998 89
= 386 698
imp 7000 89
all 7001
imp 7002 89
= 362 6081
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 6080 7008
imp 7009 89
= 127 6081
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
imp 6080 7015
imp 7016 89
imp 7010 7017
imp 7003 7018
= 225 5452
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 5450 7024
imp 7025 89
imp 6864 7026
imp 1167 7027
all 7028
spec 7029 5 1276
spec 7019 1 7030
mp 787 7031 1276
* 246 1476
s 7033
= 7 7034
imp 7035 89
all 7036
imp 7037 89
* 1 7034
+ 7039 5
= 1577 7040
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 7038 7045
imp 7046 89
imp 7047 7010
imp 7003 7048
imp 5506 6864
imp 1167 7050
all 7051
spec 7052 5 1276
spec 7049 1 7053
mp 787 7054 1276
mp 5459 7055 1276
mp 6536 7032 7056
intro 7057
= 25 362
imp 7059 89
all 7060
imp 7061 89
spec 5602 225 5603
spec 5609 225 5610
mp 897 7064 1276
mp 7062 7063 7065
mp 6999 7066 1276
mp 787 7058 7067
mp 6427 1276 7068
intro 7069
* 6 794
s 7071
= 169 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 17
= 127 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
subst 3372 5 225 1276 3374
* 893 827
s 7087
= 7 7088
imp 7089 89
all 7090
imp 7091 89
* 1 7088
+ 7093 5
= 1476 7094
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 7092 7099
imp 7100 89
* 1376 794
s 7102
= 7 7103
imp 7104 89
all 7105
imp 7106 89
* 1 7103
+ 7108 5
= 127 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7107 7114
imp 7115 89
= 224 7088
imp 7117 89
all 7118
imp 7119 89
+ 7093 127
= 1476 7121
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 7120 7126
imp 7127 89
* 1376 1476
s 7129
= 1467 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 225
= 1577 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
= 7 7130
imp 7144 89
all 7145
imp 7146 89
+ 7135 5
= 1577 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
imp 7155 3928
imp 7143 7156
* 1423 1577
s 7158
= 169 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 17
= 1648 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
= 7 7159
imp 7173 89
all 7174
imp 7175 89
+ 7164 5
= 1648 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7176 7182
imp 7183 89
imp 7184 104
imp 7172 7185
all 7186
* 246 1648
s 7188
= 169 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 17
= 2187 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
= 7 7189
imp 7203 89
all 7204
imp 7205 89
+ 7194 5
= 2187 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7206 7212
imp 7213 89
imp 7214 104
imp 7202 7215
all 7216
all 7217
= 2623 314
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 312 7223
imp 7224 89
= 2623 326
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 325 7230
imp 7231 89
imp 7232 104
imp 7225 7233
all 7234
all 7235
all 7236
spec 339 827 1276
spec 7237 794 7238
spec 7218 225 7239
spec 7187 112 7240
spec 7157 1 7241
mp 7128 7242 1276
mp 7101 7243 1276
subst 7116 112 1 7244 1276
intro 7245
* 6 1476
s 7247
= 169 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 17
= 1577 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
= 1 362
refl 225
law 7263
subst 7262 225 5 7086 7264
subst 7261 5 225 7265 1276
mp 7101 7246 7266
subst 7085 225 5 7086 7267
mp 6427 1276 7268
intro 7269
mp 6999 7070 7270
intro 7271
dne 7272
intro 7273
intro 7274
gen 7275
gen 7276
mp 6767 6997 7277
intro 7278
intro 7279
mp 6789 1276 1276
intro 7281
intro 7282
mp 6791 1276 7283
intro 7284
dne 7285
mp 6789 7280 7286
intro 7287
mp 6785 1276 1276
intro 7289
intro 7290
mp 6791 1276 7291
intro 7292
dne 7293
mp 6785 7288 7294
intro 7295
mp 6792 7296 1276
mp 6996 1276 7297
intro 7298
gen 7299
mp 6794 6989 7300
intro 7301
dne 7302
mp 6770 1276 7303
intro 7304
gen 7305
mp 6746 6763 7306
intro 7307
dne 7308
mp 6744 1276 7309
intro 7310
gen 7311
mp 6662 6733 7312
intro 7313
dne 7314
intro 7315
= 25 168
imp 7317 89
all 7318
imp 7319 89
imp 186 108
imp 7320 7321
spec 124 193 6931
spec 7322 17 7323
spec 102 1 1276
mp 102 7324 7325
mp 618 7326 1276
mp 495 7316 7327
intro 7328
intro 7329
gen 7330
mp 6681 6732 7331
mp 6665 6668 7332
intro 7333
intro 7334
intro 7335
gen 7336
gen 7337
gen 7338
gen 7339
mp 769 6652 7340
intro 7341
mp 289 1276 1276
intro 7343
intro 7344
mp 291 1276 7345
intro 7346
dne 7347
+ 5 284
= 7349 127
spec 6926 284 1276
* 5 308
+ 17 7352
= 7353 1
= 1 225
refl 127
law 7356
subst 7355 127 285 1276 7357
spec 1793 284 1794
subst 7354 285 127 7358 7359
mp 7350 7351 7360
intro 7361
mp 6928 1276 7362
intro 7363
gen 7364
mp 288 7348 7365
intro 7366
dne 7367
intro 7368
gen 7369
gen 7370
gen 7371
gen 7372
mp 736 7342 7373
intro 7374
= 7 127
imp 7376 89
all 7377
imp 7378 89
* 6 225
s 7380
* 7381 1
* 6772 17
s 7383
= 7382 7384
imp 7385 89
all 7386
imp 7387 89
imp 7379 7388
all 7389
imp 7390 89
all 7391
imp 204 567
imp 460 7393
all 7394
* 6 362
s 7396
* 7397 1
* 5380 17
s 7399
= 7398 7400
imp 7401 89
all 7402
imp 7403 89
imp 618 7404
all 7405
imp 7406 89
all 7407
imp 7408 89
imp 7395 7409
imp 559 7410
spec 635 17 1276
spec 7411 5 7412
mp 673 7413 1276
mp 680 7414 1276
= 386 6772
imp 7416 89
all 7417
imp 7418 89
+ 6777 112
= 5 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7419 7425
imp 7426 89
imp 803 6427
imp 787 7428
all 7429
all 7430
imp 7431 89
imp 7427 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
* 308 5
s 7438
* 307 225
+ 7440 17
* 7439 7441
+ 225 7442
= 7443 314
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 312 7448
imp 7449 89
* 6803 112
s 7451
* 6802 698
+ 7453 127
* 7452 7454
+ 698 7455
= 7456 700
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 697 7461
imp 7462 89
imp 707 7463
imp 691 7464
all 7465
all 7466
imp 7467 89
imp 7450 7468
imp 7469 89
s 293
* 278 127
+ 7472 5
* 7471 7473
+ 127 7474
spec 7435 7475 1276
= 25 307
imp 7477 89
all 7478
imp 7479 89
imp 121 5608
spec 175 5 1276
spec 7481 278 7482
= 128 307
imp 7484 89
all 7485
imp 7486 89
= 25 127
imp 7488 89
all 7489
imp 7490 89
= 113 225
imp 7492 89
all 7493
imp 7494 89
imp 4049 121
imp 7495 7496
= 128 17
imp 7498 89
all 7499
imp 7500 89
imp 108 740
imp 7501 7502
all 7503
spec 125 5 1276
spec 7504 112 7505
spec 7497 278 7506
mp 7491 7507 1276
+ 1849 1
= 7509 307
imp 7510 89
all 7511
imp 7512 89
= 128 1849
imp 7514 89
all 7515
imp 7516 89
* 51 225
= 2332 7518
imp 7519 89
all 7520
imp 7521 89
+ 7518 1
= 7523 5
imp 7524 89
all 7525
imp 7526 89
imp 7527 4049
imp 7522 7528
= 2364 17
imp 7530 89
all 7531
imp 7532 89
imp 108 6217
imp 7533 7534
all 7535
spec 125 112 1276
spec 7536 1769 7537
spec 7529 278 7538
= 112 1769
imp 3928 4049
spec 110 112 1276
spec 7541 1769 7542
= 1 1849
spec 56 112 1276
refl 1769
law 7546
subst 7544 1769 112 7545 7547
mp 7540 7543 7548
mp 7517 7539 7549
= 128 127
imp 7551 89
all 7552
imp 7553 89
= 447 246
imp 7555 89
all 7556
imp 7557 89
= 447 223
imp 7559 89
all 7560
imp 7561 89
= 7523 231
imp 7563 89
all 7564
imp 7565 89
imp 4049 7566
imp 7562 7567
= 447 226
imp 7569 89
all 7570
imp 7571 89
+ 1758 1
= 7573 1005
imp 7574 89
all 7575
imp 7576 89
imp 108 7577
imp 7572 7578
all 7579
= 7573 148
imp 7581 89
all 7582
imp 7583 89
imp 108 7584
imp 673 7585
all 7586
all 7587
spec 157 51 1276
spec 7588 168 7589
spec 7580 112 7590
spec 7568 112 7591
spec 451 17 1276
mp 7558 7592 7593
spec 92 112 1276
mp 7554 7594 7595
mp 7513 7550 7596
mp 7487 7508 7597
mp 7480 7483 7598
mp 312 1276 7599
* 1 7473
+ 7601 127
* 7602 279
+ 7603 5
= 7475 7604
spec 7445 7602 1276
s 650
* 7607 7441
+ 225 7608
* 1 7441
+ 7610 225
* 7611 308
+ 7612 17
= 7609 7613
* 6772 1
s 7615
* 6771 362
+ 7617 5
* 7616 7618
+ 362 7619
* 1 7618
+ 7621 362
* 7622 6772
+ 7623 5
= 7620 7624
all 7625
* 6803 1
s 7627
* 6802 17
+ 7629 5
* 7628 7630
+ 17 7631
* 1 7630
+ 7633 17
* 7634 6803
+ 7635 5
= 7632 7636
all 7637
all 7638
spec 648 278 1276
spec 7639 127 7640
spec 7626 5 7641
spec 7614 1 7642
mp 7605 7606 7643
intro 7644
mp 7447 7600 7645
intro 7646
mp 7450 1276 7647
* 693 1
= 7649 7455
imp 7650 89
all 7651
imp 7652 89
* 5943 1
= 7654 5
imp 7655 89
all 7656
imp 7657 89
+ 794 5
= 7659 5980
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 5979 7664
imp 7665 89
imp 7658 7666
imp 5987 7667
+ 7617 112
* 7384 7669
= 169 5989
imp 7671 89
all 7672
imp 7673 89
+ 5994 17
= 827 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7674 7680
imp 7681 89
* 5989 1
= 7683 5
imp 7684 89
all 7685
imp 7686 89
+ 827 5
= 7688 7675
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7674 7693
imp 7694 89
imp 7687 7695
imp 7682 7696
all 7697
= 169 6544
imp 7699 89
all 7700
imp 7701 89
+ 6549 17
= 1476 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
* 6544 1
= 7711 5
imp 7712 89
all 7713
imp 7714 89
+ 1476 5
= 7716 7703
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7702 7721
imp 7722 89
imp 7715 7723
imp 7710 7724
all 7725
all 7726
= 1577 314
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 312 7732
imp 7733 89
+ 1577 5
= 7735 314
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 312 7740
imp 7741 89
imp 654 7742
imp 7734 7743
all 7744
all 7745
all 7746
spec 668 362 1276
spec 7747 225 7748
spec 7727 5 7749
spec 7698 1 7750
spec 7668 7670 7751
mp 707 7752 1276
= 7649 7452
imp 7754 89
all 7755
imp 7756 89
* 893 698
s 7758
* 7759 127
s 7760
= 7654 7761
imp 7762 89
all 7763
imp 7764 89
* 7761 5
= 7654 7766
imp 7767 89
all 7768
imp 7769 89
imp 7765 7770
= 7683 17
imp 7772 89
all 7773
imp 7774 89
= 7683 69
imp 7776 89
all 7777
imp 7778 89
imp 7775 7779
all 7780
spec 480 7381 1276
spec 7781 7384 7782
spec 7771 7669 7783
= 7 362
imp 7785 89
all 7786
imp 7787 89
* 6 698
s 7789
* 7790 1
= 7791 7761
imp 7792 89
all 7793
imp 7794 89
imp 7788 7795
spec 7796 5 1276
mp 691 7797 1276
mp 7757 7784 7798
mp 7653 7753 7799
intro 7800
intro 7801
gen 7802
gen 7803
mp 7467 7648 7804
intro 7805
mp 7470 7476 7806
intro 7807
mp 7437 1276 7808
intro 7809
gen 7810
mp 7392 7415 7811
intro 7812
dne 7813
intro 7814
intro 7815
intro 7816
gen 7817
gen 7818
gen 7819
gen 7820
mp 731 7375 7821
intro 7822
mp 312 1276 1276
intro 7824
intro 7825
mp 320 1276 7826
intro 7827
dne 7828
mp 312 1276 7829
mp 318 1276 1276
intro 7831
intro 7832
mp 320 1276 7833
intro 7834
dne 7835
+ 362 17
= 7837 7420
imp 7838 89
all 7839
imp 7840 89
= 7615 17
imp 7842 89
all 7843
+ 698 112
+ 6808 127
= 7845 7846
imp 7847 89
all 7848
imp 7849 89
* 8 6772
+ 7851 112
= 7837 7852
spec 7848 8 1276
* 18 6803
+ 7855 127
= 3484 7856
* 5 6772
+ 7858 112
= 1 698
refl 362
law 7861
subst 7860 362 7859 1276 7862
* 17 6803
+ 7864 127
+ 7865 1
= 7866 7856
* 6803 5
= 1 7868
refl 7615
law 7870
subst 7869 7615 17 1276 7871
subst 3931 17 7615 7872 3939
+ 7865 7868
= 7874 1
* 127 225
* 1 7876
* 5 7876
+ 415 112
+ 7878 7879
+ 5 7880
+ 1981 7881
+ 7877 7882
+ 1 7883
= 1 7856
= 7856 1
+ 7878 415
+ 5 7887
+ 1981 7888
+ 7877 7889
+ 1 7890
+ 7891 112
* 225 362
* 5 7893
* 17 7893
+ 7895 3929
+ 17 7896
+ 363 7897
+ 7894 7898
+ 5 7899
+ 7900 127
= 7901 1
+ 7890 112
+ 1 7903
+ 7899 127
+ 5 7905
= 7906 8
= 7905 1
+ 7889 112
+ 7877 7909
+ 7898 127
+ 7894 7911
+ 7894 1
= 7912 7913
= 7911 1
+ 7888 112
+ 1981 7916
+ 7897 127
+ 363 7918
+ 363 1
= 7919 7920
= 7918 1
+ 7887 112
+ 5 7923
+ 7896 127
+ 17 7925
= 7926 25
+ 7896 1
+ 3929 1
+ 7895 7929
= 7928 7930
* 362 698
* 112 7932
+ 7933 5
+ 7934 1
+ 7933 8
= 7935 7936
all 7937
spec 23 7878 1276
spec 7938 415 7939
spec 7931 112 7940
refl 7924
law 7942
subst 7927 7923 7880 7941 7943
+ 7897 1
+ 17 7928
= 7945 7946
+ 112 8
= 159 7948
all 7949
spec 23 5 1276
spec 7950 7887 7951
spec 7947 112 7952
subst 7922 7924 7881 7944 7953
refl 7917
law 7955
subst 7921 7916 7881 7954 7956
+ 7898 1
+ 363 7945
= 7958 7959
* 17 698
+ 7961 5
+ 7962 1
+ 7961 8
= 7963 7964
all 7965
spec 23 1981 1276
spec 7966 7888 7967
spec 7960 112 7968
subst 7915 7917 7882 7957 7969
refl 7910
law 7971
subst 7914 7909 7882 7970 7972
+ 7899 1
+ 7894 7958
= 7974 7975
* 17 7932
+ 7977 5
+ 7978 1
+ 7977 8
= 7979 7980
all 7981
spec 23 7877 1276
spec 7982 7889 7983
spec 7976 112 7984
subst 7908 7910 7883 7973 7985
refl 7904
law 7987
subst 7907 7903 7883 7986 7988
+ 7900 1
+ 5 7974
= 7990 7991
spec 23 1 1276
spec 22 7890 7993
spec 7992 112 7994
subst 7902 7904 7884 7989 7995
= 7856 4874
= 7855 1
+ 7876 225
+ 51 7999
* 13 8000
+ 5 17
+ 7893 362
+ 51 8003
* 8002 8004
= 8005 1
+ 7877 1981
+ 1 8007
+ 8008 7888
+ 7894 363
+ 5 8010
+ 8011 7897
= 8012 1
+ 8007 7888
+ 1 8014
+ 8010 7897
+ 5 8016
= 8017 8
+ 8010 1
+ 7894 7920
= 8019 8020
spec 7982 1981 7983
spec 8021 7888 8022
refl 8015
law 8024
subst 8018 8014 7890 8023 8025
+ 8011 1
+ 5 8019
= 8027 8028
spec 22 8007 7993
spec 8029 7888 8030
subst 8013 8015 7891 8026 8031
* 1 8000
* 5 8000
+ 8033 8034
* 5 8004
* 17 8004
+ 8036 8037
= 8038 1
+ 8008 8034
+ 8011 8037
= 8041 8027
= 8037 1
* 5 51
* 5 7999
+ 8044 8045
* 17 51
* 17 8003
+ 8047 8048
= 8049 1
+ 5 8045
+ 17 8048
= 8052 25
+ 7893 1
* 17 8054
+ 7895 70
= 8055 8056
* 112 8
+ 148 469
= 8058 8059
all 8060
spec 74 5 1276
spec 8061 7876 8062
spec 8057 225 8063
refl 8051
law 8065
subst 8053 8045 7887 8064 8066
+ 1 8048
= 8049 8068
refl 8046
law 8070
subst 8069 8044 5 3151 8071
subst 8050 8051 7888 8067 8072
* 17 447
+ 8047 70
= 8074 8075
spec 8061 51 8062
spec 8076 7999 8077
subst 8043 8046 7888 8073 8078
refl 8040
law 8080
subst 8042 8034 7888 8079 8081
+ 1 8037
= 8038 8083
= 8036 1
* 1 7999
+ 52 8086
* 5 8003
+ 8044 8088
= 8089 1
+ 1 8086
+ 5 8088
= 8092 8
* 5 8054
+ 7894 59
= 8094 8095
spec 74 1 1276
spec 73 7876 8097
spec 8096 225 8098
refl 8091
law 8100
subst 8093 8086 8007 8099 8101
+ 1 8088
= 8089 8103
spec 53 1 1276
refl 8087
law 8106
subst 8104 52 1 8105 8107
subst 8090 8091 8008 8102 8108
* 5 447
+ 8044 59
= 8110 8111
spec 73 51 8097
spec 8112 7999 8113
subst 8085 8087 8008 8109 8114
refl 8035
law 8116
subst 8084 8033 8008 8115 8117
subst 8039 8040 8009 8082 8118
* 8002 1
+ 59 70
= 8120 8121
spec 80 1 1276
spec 79 5 8123
spec 8122 8000 8124
subst 8006 8035 8009 8119 8125
subst 8006 8009 7891 8032 8126
* 13 6772
* 8002 6803
= 8129 8120
= 6803 1
+ 7999 51
+ 8003 51
= 8133 1
+ 51 225
+ 7876 8135
+ 7893 447
+ 51 8054
= 8137 8138
+ 7932 8
+ 7932 1
+ 5 8141
= 8140 8142
all 8143
spec 34 7876 1276
spec 8144 51 8145
spec 8139 225 8146
+ 7876 3526
+ 362 51
+ 7893 8149
= 8150 8054
+ 1 362
= 2364 8152
spec 15 225 1276
spec 8153 51 8154
refl 8148
law 8156
subst 8151 3526 8135 8155 8157
+ 8003 1
+ 7893 2364
= 8159 8160
+ 7932 5
+ 8162 1
= 8163 8140
all 8164
spec 23 7876 1276
spec 8165 225 8166
spec 8161 51 8167
subst 8134 8148 8136 8158 8168
subst 8134 8136 8000 8147 8169
s 7999
= 1 8133
+ 7999 0
s 8173
+ 8003 0
s 8175
= 8176 193
add0 7999
law 8178
refl 8174
law 8180
subst 8177 8173 7999 8179 8181
addS 7999 0
law 8183
subst 8134 8174 8171 8182 8184
refl 8132
law 8186
subst 8172 8132 8171 8185 8187
= 6803 193
= 6802 1
* 3512 225
* 8135 362
= 8192 1
+ 225 7876
spec 8153 7876 8154
+ 7518 7876
* 51 362
+ 8197 7893
+ 1 7893
= 8198 8199
spec 56 225 1276
refl 8196
law 8202
subst 8200 7518 225 8201 8203
* 8135 1
+ 55 1980
= 8205 8206
spec 4866 127 4867
spec 8207 225 8208
subst 8193 8196 8194 8204 8209
subst 8193 8194 7999 8195 8210
= 6802 3256
= 226 1
= 1 3526
= 3526 1
= 3062 193
add0 127
law 8217
refl 4881
law 8219
subst 8216 4880 127 8218 8220
addS 127 0
law 8222
subst 8215 4881 223 8221 8223
refl 3524
law 8225
subst 8214 3524 223 8224 8226
subst 8213 3524 3512 3529 8227
refl 6771
law 8229
subst 8212 223 3512 8228 8230
subst 8190 8191 7999 8211 8231
refl 6772
law 8233
subst 8189 6771 7999 8232 8234
subst 8131 8171 8132 8188 8235
subst 8131 8132 8000 8170 8236
refl 8128
law 8238
subst 8130 6772 8000 8237 8239
= 7855 6808
spec 1793 1 1794
refl 7851
law 8243
subst 8241 8 13 8242 8244
subst 7998 8128 8001 8240 8245
subst 7998 8001 7891 8127 8246
refl 7852
law 8248
subst 7997 7851 7891 8247 8249
subst 7886 7892 7884 7996 8250
subst 7885 7852 7884 8251 8249
+ 7881 8008
+ 3929 127
+ 7895 8254
+ 17 8255
+ 8256 8011
= 8257 1
+ 1981 7880
+ 7877 8259
+ 1 8260
+ 5 8261
+ 363 8255
+ 7894 8263
+ 5 8264
+ 17 8265
= 8266 1
+ 5 8260
+ 1 8268
+ 17 8264
+ 5 8270
= 8271 8
= 8270 1
+ 5 8259
+ 7877 8274
+ 17 8263
+ 7894 8276
= 8277 7913
+ 17 7920
+ 363 25
= 8279 8280
+ 5 113
= 7948 8282
all 8283
spec 34 5 1276
spec 8284 1981 8285
spec 8281 7880 8286
refl 8275
law 8288
subst 8278 8274 7882 8287 8289
+ 17 7913
+ 7894 25
= 8291 8292
spec 8284 7877 8285
spec 8293 8259 8294
subst 8273 8275 7883 8290 8295
refl 8269
law 8297
subst 8272 8268 7883 8296 8298
spec 8284 1 8285
spec 32 8260 8300
subst 8267 8269 7884 8299 8301
+ 7880 8008
+ 5 8303
+ 8255 8011
+ 17 8305
= 8306 25
= 8305 1
+ 1981 7879
+ 7877 8309
+ 1 8310
+ 7878 8311
+ 363 8254
+ 7894 8313
+ 5 8314
+ 7895 8315
= 8316 1
+ 7878 8310
+ 1 8318
+ 7895 8314
+ 5 8320
= 8321 8
= 8320 1
+ 7878 8309
+ 7877 8324
+ 7895 8313
+ 7894 8326
= 8327 7913
+ 7895 7920
+ 7895 1
+ 363 8330
= 8329 8331
+ 7933 1
+ 5 8333
= 7936 8334
all 8335
spec 34 7878 1276
spec 8336 1981 8337
spec 8332 7879 8338
refl 8325
law 8340
subst 8328 8324 8259 8339 8341
+ 7895 7913
+ 7894 8330
= 8343 8344
spec 8336 7877 8337
spec 8345 8309 8346
subst 8323 8325 8260 8342 8347
refl 8319
law 8349
subst 8322 8318 8260 8348 8350
+ 7895 8
+ 5 8330
= 8352 8353
spec 8336 1 8337
spec 8354 8310 8355
subst 8317 8319 8261 8351 8356
+ 7879 8008
+ 7878 8358
+ 8254 8011
+ 7895 8360
= 8361 8330
= 8360 1
+ 1981 112
+ 7877 8364
+ 1 8365
+ 415 8366
+ 363 127
+ 7894 8368
+ 5 8369
+ 3929 8370
= 8371 1
+ 415 8365
+ 1 8373
+ 3929 8369
+ 5 8375
= 8376 8
= 8375 1
+ 415 8364
+ 7877 8379
+ 3929 8368
+ 7894 8381
= 8382 7913
+ 3929 7920
+ 363 7929
= 8384 8385
+ 4998 8
+ 4998 1
+ 5 8388
= 8387 8389
all 8390
spec 34 415 1276
spec 8391 1981 8392
spec 8386 112 8393
refl 8380
law 8395
subst 8383 8379 8309 8394 8396
+ 3929 7913
+ 7894 7929
= 8398 8399
spec 8391 7877 8392
spec 8400 8364 8401
subst 8378 8380 8310 8397 8402
refl 8374
law 8404
subst 8377 8373 8310 8403 8405
+ 3929 8
+ 5 7929
= 8407 8408
spec 8391 1 8392
spec 8409 8365 8410
subst 8372 8374 8311 8406 8411
+ 112 8008
+ 415 8413
+ 127 8011
+ 3929 8415
= 8416 7929
= 8415 1
+ 112 8007
+ 1 8419
+ 127 8010
+ 5 8421
= 8422 8
= 8421 1
+ 112 1981
+ 7877 8425
+ 127 363
+ 7894 8427
= 8428 7913
spec 4875 1981 4876
refl 8426
law 8431
subst 8429 8425 8364 8430 8432
+ 127 7913
+ 7894 128
= 8434 8435
+ 225 8
+ 5 2332
= 8437 8438
all 8439
spec 34 112 1276
spec 8440 7877 8441
spec 8436 1981 8442
subst 8424 8426 8365 8433 8443
refl 8420
law 8445
subst 8423 8419 8365 8444 8446
spec 8440 1 8441
spec 3519 8007 8448
subst 8418 8420 8366 8447 8449
refl 8414
law 8451
subst 8417 8413 8366 8450 8452
+ 8254 1
+ 3929 128
= 8454 8455
+ 4998 5
+ 8457 1
= 8458 8387
all 8459
spec 23 415 1276
spec 8460 112 8461
spec 8456 8008 8462
subst 8363 8414 8367 8453 8463
subst 8363 8367 8311 8412 8464
refl 8359
law 8466
subst 8362 8358 8311 8465 8467
+ 8255 1
+ 7895 8454
= 8469 8470
spec 7938 7879 7939
spec 8471 8008 8472
subst 8308 8359 8312 8468 8473
subst 8308 8312 8261 8357 8474
refl 8304
law 8476
subst 8307 8303 8261 8475 8477
+ 8256 1
+ 17 8469
= 8479 8480
spec 7950 7880 7951
spec 8481 8008 8482
subst 8258 8304 8262 8478 8483
subst 8258 8262 7884 8302 8484
+ 7881 7615
+ 8256 7868
= 8487 8479
= 7868 1
* 8000 1
* 8004 5
= 8491 1
* 7999 1
+ 55 8493
* 8003 5
+ 343 8495
= 8496 1
+ 1 8493
+ 5 8495
= 8499 8
= 8495 1
* 7876 1
+ 8502 1980
* 7893 5
+ 8504 1871
= 8505 1
+ 7877 1980
+ 7894 1871
= 8508 7913
* 362 1
= 8510 3256
spec 66 225 1276
spec 8511 1 8512
refl 8507
law 8514
subst 8509 1980 1981 8513 8515
+ 1 1871
= 8505 8517
= 8504 1
* 127 1981
* 225 363
= 8521 1
* 3390 225
* 415 1
* 5 1980
= 8524 8525
spec 85 127 3386
spec 8526 225 8527
* 2479 225
* 3401 362
= 8530 3256
spec 1982 1 1983
refl 8529
law 8533
subst 8531 2479 3390 8532 8534
= 1 8530
* 1871 1
* 362 59
= 8537 8538
all 8539
spec 86 127 1276
spec 8540 1 8541
spec 3404 225 8542
subst 8536 8529 8520 8543 8534
subst 8522 8529 8523 8535 8544
subst 8522 8523 7877 8528 8545
* 127 1980
* 225 1871
= 8548 1980
refl 8547
law 8550
subst 8549 1980 1981 8513 8551
* 7893 1
* 225 8510
= 8553 8554
spec 8540 225 8541
spec 8555 1 8556
subst 8519 8547 8520 8552 8557
subst 8519 8520 7877 8546 8558
refl 8503
law 8560
subst 8518 8502 7877 8559 8561
subst 8506 8507 8007 8516 8562
* 8003 1
+ 8553 8510
= 8564 8565
* 8162 1
* 7932 1
+ 8568 59
= 8567 8569
all 8570
spec 80 7876 1276
spec 8571 225 8572
spec 8566 1 8573
subst 8501 8503 8007 8563 8574
refl 8498
law 8576
subst 8500 8493 8007 8575 8577
+ 1 8495
= 8496 8579
spec 56 1 1276
refl 8494
law 8582
subst 8580 55 1 8581 8583
subst 8497 8498 8008 8578 8584
* 8004 1
+ 55 8564
= 8586 8587
spec 4866 7999 4867
spec 8588 1 8589
subst 8492 8494 8008 8585 8590
= 7868 64
subst 8592 6772 8000 8237 7871
subst 8489 8490 8008 8591 8593
refl 8486
law 8595
subst 8488 7615 8008 8594 8596
+ 1 7868
= 7874 8598
= 7865 1
= 7865 4874
= 7864 1
= 7864 70
refl 7858
law 8604
subst 8603 6772 8000 8237 8605
subst 8602 8034 7888 8079 8606
refl 7859
law 8608
subst 8601 7858 7888 8607 8609
subst 8600 7916 7881 7954 8610
+ 7859 7615
refl 8612
law 8613
subst 8599 7859 7881 8611 8614
subst 7875 8486 8253 8597 8615
subst 7875 8253 7884 8485 8616
subst 7875 7884 7852 8252 8617
subst 7867 7615 17 7873 8618
subst 7857 7859 362 7863 8619
mp 7853 7854 8620
intro 8621
mp 7850 1276 8622
intro 8623
gen 8624
mp 7844 1276 8625
intro 8626
dne 8627
mp 7841 1276 8628
intro 8629
gen 8630
mp 317 7836 8631
intro 8632
dne 8633
mp 659 7830 8634
intro 8635
intro 8636
intro 8637
gen 8638
gen 8639
gen 8640
gen 8641
gen 8642
mp 669 7823 8643
intro 8644
+ 3058 17
* 770 8646
+ 112 8647
= 8648 1
* 1 4692
* 17 112
* 1 8651
* 112 112
* 17 8653
* 1 8654
+ 17 8651
+ 5 8656
+ 8655 8657
+ 8652 8658
+ 8650 8659
+ 64 8660
* 5 8646
+ 8662 112
* 8663 223
+ 8664 17
= 1 8665
= 8665 1
+ 8655 8656
+ 8652 8668
+ 8650 8669
+ 64 8670
+ 8671 5
* 5 17
* 5 4697
* 112 127
* 5 8675
* 127 127
* 112 8677
* 5 8678
+ 112 8675
+ 8679 8680
+ 8676 8681
+ 8674 8682
+ 8673 8683
+ 8684 17
= 8685 1
+ 8670 5
+ 64 8687
+ 8683 17
+ 8673 8689
+ 8673 1
= 8690 8691
= 8689 1
+ 8669 5
+ 8650 8694
+ 8682 17
+ 8674 8696
+ 8674 1
= 8697 8698
= 8696 1
+ 8668 5
+ 8652 8701
+ 8681 17
+ 8676 8703
+ 8676 1
= 8704 8705
= 8703 1
+ 8656 5
+ 8655 8708
+ 8680 17
+ 8679 8710
+ 8679 1
= 8711 8712
= 8710 1
+ 5 8651
+ 17 8715
+ 112 25
+ 17 113
= 8717 8718
spec 3520 5 3521
spec 8719 8651 8720
+ 8651 5
+ 17 8722
+ 8675 17
+ 112 8724
= 8725 113
+ 8675 1
+ 1 8675
= 8727 8728
spec 15 8651 1276
spec 8729 5 8730
refl 8723
law 8732
subst 8726 8722 8715 8731 8733
+ 8680 1
+ 112 8727
= 8735 8736
spec 3539 8651 3540
spec 8737 5 8738
subst 8714 8723 8716 8734 8739
subst 8714 8716 8657 8721 8740
refl 8709
law 8742
subst 8713 8708 8657 8741 8743
+ 8681 1
+ 8679 8735
= 8745 8746
* 225 225
* 127 8748
* 17 8749
+ 8750 5
+ 8751 1
+ 8750 8
= 8752 8753
all 8754
spec 23 8655 1276
spec 8755 8656 8756
spec 8747 5 8757
subst 8707 8709 8658 8744 8758
refl 8702
law 8760
subst 8706 8701 8658 8759 8761
+ 8682 1
+ 8676 8745
= 8763 8764
* 17 7876
+ 8766 5
+ 8767 1
+ 8766 8
= 8768 8769
all 8770
spec 23 8652 1276
spec 8771 8668 8772
spec 8765 5 8773
subst 8700 8702 8659 8762 8774
refl 8695
law 8776
subst 8699 8694 8659 8775 8777
+ 8683 1
+ 8674 8763
= 8779 8780
* 17 901
+ 8782 5
+ 8783 1
+ 8782 8
= 8784 8785
all 8786
spec 23 8650 1276
spec 8787 8669 8788
spec 8781 5 8789
subst 8693 8695 8660 8778 8790
refl 8688
law 8792
subst 8692 8687 8660 8791 8793
+ 8684 1
+ 8673 8779
= 8795 8796
+ 8722 1
+ 8651 8
= 8798 8799
all 8800
spec 23 64 1276
spec 8801 8670 8802
spec 8797 5 8803
subst 8686 8688 8661 8794 8804
= 8665 42
= 8664 1
+ 8652 17
+ 64 8808
* 8809 3458
+ 8676 112
+ 8673 8811
* 8812 3512
= 8813 1
+ 64 8650
+ 8815 8669
+ 8673 8674
+ 8817 1
+ 8673 8698
= 8818 8819
spec 8801 8650 8802
spec 8820 8669 8821
* 64 3458
* 8808 3458
+ 8823 8824
* 8673 3512
* 8811 3512
+ 8826 8827
= 8828 1
+ 8815 8824
+ 8817 8827
= 8831 8818
= 8827 1
+ 8652 8655
+ 8834 8656
+ 8676 8679
+ 8836 1
+ 8676 8712
= 8837 8838
spec 8771 8655 8772
spec 8839 8656 8840
* 8652 3458
* 17 3458
+ 8842 8843
* 8676 3512
* 112 3512
+ 8845 8846
= 8847 1
+ 8834 8843
+ 8836 8846
= 8850 8837
= 8846 1
+ 8047 8651
* 112 51
+ 8854 8675
= 8855 8728
spec 53 17 1276
refl 8853
law 8858
subst 8856 8047 17 8857 8859
* 112 447
+ 8854 469
= 8861 8862
* 127 8
+ 1863 2479
= 8864 8865
all 8866
spec 74 17 1276
spec 8867 51 8868
spec 8863 112 8869
subst 8852 8853 8656 8860 8870
refl 8849
law 8872
subst 8851 8843 8656 8871 8873
+ 1 8846
= 8847 8875
= 8845 1
* 8652 51
* 8652 112
+ 8878 8879
* 8676 51
* 8676 127
+ 8881 8882
= 8883 1
+ 8652 8879
+ 8676 8882
= 8886 8705
= 8882 1
* 8651 112
* 1 8889
* 8675 127
* 5 8891
= 8892 59
* 8675 1
* 112 2479
= 8894 8895
all 3400
spec 86 17 1276
spec 8897 112 8898
spec 8896 112 8899
refl 8890
law 8901
subst 8893 8889 8654 8900 8902
* 8676 1
* 5 8894
= 8904 8905
spec 85 8651 3386
spec 8906 112 8907
subst 8888 8890 8655 8903 8908
refl 8885
law 8910
subst 8887 8879 8655 8909 8911
+ 1 8882
= 8883 8913
spec 53 8652 1276
refl 8880
law 8916
subst 8914 8878 8652 8915 8917
subst 8884 8885 8834 8912 8918
* 8676 447
+ 8881 8904
= 8920 8921
* 8766 8
* 8766 5
* 8766 1
+ 8924 8925
= 8923 8926
all 8927
spec 74 8652 1276
spec 8928 51 8929
spec 8922 112 8930
subst 8877 8880 8834 8919 8931
refl 8844
law 8933
subst 8876 8842 8834 8932 8934
subst 8848 8849 8835 8874 8935
* 8811 1
+ 8904 469
= 8937 8938
* 8767 1
+ 8925 59
= 8940 8941
all 8942
spec 80 8652 1276
spec 8943 17 8944
spec 8939 3458 8945
subst 8833 8844 8835 8936 8946
subst 8833 8835 8669 8841 8947
refl 8830
law 8949
subst 8832 8824 8669 8948 8950
+ 1 8827
= 8828 8952
= 8826 1
* 64 51
* 64 112
+ 8955 8956
* 8673 51
* 8673 127
+ 8958 8959
= 8960 1
+ 64 8956
+ 8673 8959
= 8963 8691
* 8673 1
* 5 70
= 8965 8966
spec 85 5 3386
spec 8967 112 8968
refl 8962
law 8970
subst 8964 8956 8650 8969 8971
+ 1 8959
= 8960 8973
spec 53 64 1276
refl 8957
law 8976
subst 8974 8955 64 8975 8977
subst 8961 8962 8815 8972 8978
* 8673 447
+ 8958 8965
= 8980 8981
* 8651 8
* 8651 5
* 8651 1
+ 8984 8985
= 8983 8986
all 8987
spec 74 64 1276
spec 8988 51 8989
spec 8982 112 8990
subst 8954 8957 8815 8979 8991
refl 8825
law 8993
subst 8953 8823 8815 8992 8994
subst 8829 8830 8816 8951 8995
* 8812 1
+ 8965 8937
= 8997 8998
* 8722 1
+ 8985 59
= 9000 9001
all 9002
spec 80 64 1276
spec 9003 8808 9004
spec 8999 3458 9005
subst 8814 8825 8816 8996 9006
subst 8814 8816 8671 8822 9007
* 8809 246
* 8812 223
= 9010 8997
refl 9009
law 9012
subst 9011 246 3458 4894 9013
* 1 223
= 8664 9015
= 8663 1
+ 64 8652
+ 9018 17
+ 8673 8676
+ 9020 1
+ 8673 8705
= 9021 9022
spec 8801 8652 8802
spec 9023 17 9024
= 8663 3484
= 8662 1
* 1 8715
* 5 25
+ 8673 59
= 9029 9030
spec 73 5 8097
spec 9031 8651 9032
= 8662 59
= 8646 1
= 8646 42
spec 3391 17 3392
refl 638
law 9038
subst 9036 548 8651 9037 9039
subst 9035 8722 8715 8731 9040
refl 641
law 9042
subst 9034 638 8715 9041 9043
subst 9027 9028 9018 9033 9044
refl 642
law 9046
subst 9026 641 9018 9045 9047
subst 9017 9019 8809 9025 9048
refl 643
law 9050
subst 9016 642 8809 9049 9051
subst 8807 9009 8810 9014 9052
subst 8807 8810 8671 9008 9053
refl 644
law 9055
subst 8806 643 8671 9054 9056
subst 8667 8672 8661 8805 9057
subst 8666 644 8661 9058 9056
+ 8655 8715
+ 8652 9060
+ 8650 9061
+ 64 9062
+ 17 9063
+ 17 8675
+ 8679 9065
+ 8676 9066
+ 8674 9067
+ 8673 9068
+ 112 9069
= 9070 1
+ 17 9062
+ 64 9072
+ 112 9068
+ 8673 9074
= 9075 8691
= 9074 1
+ 17 9061
+ 8650 9078
+ 112 9067
+ 8674 9080
= 9081 8698
= 9080 1
+ 17 9060
+ 8652 9084
+ 112 9066
+ 8676 9086
= 9087 8705
= 9086 1
+ 8655 8716
+ 112 9065
+ 8679 9091
= 9092 8712
refl 9090
law 9094
subst 9093 8716 8657 8721 9095
+ 112 8712
+ 8679 113
= 9097 9098
spec 3520 8655 3521
spec 9099 8715 9100
subst 9089 9090 8658 9096 9101
refl 9085
law 9103
subst 9088 9084 8658 9102 9104
+ 112 8705
+ 8676 113
= 9106 9107
spec 3520 8652 3521
spec 9108 9060 9109
subst 9083 9085 8659 9105 9110
refl 9079
law 9112
subst 9082 9078 8659 9111 9113
+ 112 8698
+ 8674 113
= 9115 9116
spec 3520 8650 3521
spec 9117 9061 9118
subst 9077 9079 8660 9114 9119
refl 9073
law 9121
subst 9076 9072 8660 9120 9122
+ 112 8691
+ 8673 113
= 9124 9125
spec 3520 64 3521
spec 9126 9062 9127
subst 9071 9073 8661 9123 9128
= 8648 113
= 8647 1
+ 1 1032
+ 51 9132
* 9133 8715
+ 5 1754
+ 51 9135
* 9136 9065
= 9137 1
+ 8650 8834
+ 64 9139
+ 8715 9140
+ 8674 8836
+ 8673 9142
+ 9065 9143
= 9144 1
+ 8655 8651
+ 8652 9146
+ 8650 9147
+ 64 9148
+ 5 9149
+ 8679 8675
+ 8676 9151
+ 8674 9152
+ 8673 9153
+ 17 9154
= 9155 1
+ 5 9148
+ 64 9157
+ 17 9153
+ 8673 9159
= 9160 8691
= 9159 1
+ 5 9147
+ 8650 9163
+ 17 9152
+ 8674 9165
= 9166 8698
= 9165 1
+ 5 9146
+ 8652 9169
+ 17 9151
+ 8676 9171
= 9172 8705
+ 17 8712
+ 8679 25
= 9174 9175
spec 8284 8655 8285
spec 9176 8651 9177
refl 9170
law 9179
subst 9173 9169 9060 9178 9180
+ 17 8705
+ 8676 25
= 9182 9183
spec 8284 8652 8285
spec 9184 9146 9185
subst 9168 9170 9061 9181 9186
refl 9164
law 9188
subst 9167 9163 9061 9187 9189
+ 17 8698
+ 8674 25
= 9191 9192
spec 8284 8650 8285
spec 9193 9147 9194
subst 9162 9164 9062 9190 9195
refl 9158
law 9197
subst 9161 9157 9062 9196 9198
+ 17 8691
+ 8673 25
= 9200 9201
spec 8284 64 8285
spec 9202 9148 9203
subst 9156 9158 9063 9199 9204
+ 8651 9140
+ 5 9206
+ 8675 9143
+ 17 9208
= 9209 25
= 9208 1
+ 8651 9139
+ 64 9212
+ 8675 9142
+ 8673 9214
= 9215 8691
= 9214 1
+ 8651 8834
+ 8650 9218
+ 8675 8836
+ 8674 9220
= 9221 8698
= 9220 1
+ 8651 8655
+ 8652 9224
+ 8675 8679
+ 8676 9226
= 9227 8705
spec 8729 8655 8730
refl 9225
law 9230
subst 9228 9224 9146 9229 9231
+ 8675 8705
+ 8676 8727
= 9233 9234
+ 7876 8
+ 7876 1
+ 5 9237
= 9236 9238
all 9239
spec 34 8651 1276
spec 9240 8652 9241
spec 9235 8655 9242
subst 9223 9225 9147 9232 9243
refl 9219
law 9245
subst 9222 9218 9147 9244 9246
+ 8675 8698
+ 8674 8727
= 9248 9249
spec 9240 8650 9241
spec 9250 8834 9251
subst 9217 9219 9148 9247 9252
refl 9213
law 9254
subst 9216 9212 9148 9253 9255
+ 8675 8691
+ 8673 8727
= 9257 9258
spec 9240 64 9241
spec 9259 9139 9260
subst 9211 9213 9149 9256 9261
refl 9207
law 9263
subst 9210 9206 9149 9262 9264
+ 9065 1
+ 17 8727
= 9266 9267
spec 7950 8651 7951
spec 9268 9140 9269
subst 9145 9207 9150 9265 9270
subst 9145 9150 9063 9205 9271
* 51 8715
* 9132 8715
+ 9273 9274
* 51 9065
* 9135 9065
+ 9276 9277
= 9278 1
+ 8715 9274
+ 9065 9277
= 9281 9266
= 9277 1
+ 8650 8655
+ 9018 9284
+ 8674 8679
+ 9020 9286
= 9287 1
+ 8652 9284
+ 64 9289
+ 8676 9286
+ 8673 9291
= 9292 8691
+ 8676 8698
+ 8674 8705
= 9294 9295
+ 8766 1
+ 5 9297
= 8769 9298
all 9299
spec 34 8652 1276
spec 9300 8650 9301
spec 9296 8655 9302
refl 9290
law 9304
subst 9293 9289 9139 9303 9305
spec 9023 9284 9024
subst 9288 9290 9140 9306 9307
* 1032 8715
+ 9028 9309
* 5 9065
* 1754 9065
+ 9311 9312
= 9313 1
+ 9018 9309
+ 9020 9312
= 9316 9021
= 9312 1
* 1032 5
* 1032 8651
+ 9319 9320
* 1754 17
* 1754 8675
+ 9322 9323
= 9324 1
+ 8650 9320
+ 8674 9323
= 9327 8698
= 9323 1
* 112 8651
* 1 9330
* 127 8675
* 5 9332
= 9333 59
= 9332 1
* 548 112
* 3058 127
= 9337 3390
refl 9336
law 9339
subst 9338 548 8651 9037 9340
= 1 9337
* 3058 1
* 127 469
= 9343 9344
spec 3405 17 3406
spec 9345 112 9346
subst 9342 9336 9330 9347 9340
subst 9335 9336 8889 9341 9348
subst 9335 8889 8654 8900 9349
refl 9331
law 9351
subst 9334 9330 8654 9350 9352
spec 3385 8651 3387
subst 9329 9331 8655 9353 9354
refl 9326
law 9356
subst 9328 9320 8655 9355 9357
+ 1 9323
= 9324 9359
= 9322 1
* 1 148
* 5 146
= 9363 59
refl 9362
law 9365
subst 9364 148 4692 4705 9366
spec 3385 5 3387
subst 9361 9362 8650 9367 9368
refl 9321
law 9370
subst 9360 9319 8650 9369 9371
subst 9325 9326 9284 9358 9372
* 1754 25
+ 9322 3383
= 9374 9375
* 1725 8
* 1725 5
* 1725 1
+ 9378 9379
= 9377 9380
all 9381
spec 74 1032 1276
spec 9382 5 9383
spec 9376 8651 9384
subst 9318 9321 9284 9373 9385
refl 9315
law 9387
subst 9317 9309 9284 9386 9388
+ 1 9312
= 9313 9390
refl 9310
law 9392
subst 9391 9028 9018 9033 9393
subst 9314 9315 9285 9389 9394
* 9135 1
+ 59 3383
= 9396 9397
spec 79 1032 8123
spec 9398 8715 9399
subst 9283 9310 9285 9395 9400
subst 9283 9285 9140 9308 9401
refl 9280
law 9403
subst 9282 9274 9140 9402 9404
+ 1 9277
= 9278 9406
= 9276 1
* 51 8651
+ 343 9409
* 51 8675
+ 1758 9411
= 9412 1
+ 5 9409
+ 17 9411
= 9415 25
spec 56 8651 1276
refl 9414
law 9418
subst 9416 9409 8651 9417 9419
+ 1 9411
= 9412 9421
refl 9410
law 9423
subst 9422 343 5 1816 9424
subst 9413 9414 8715 9420 9425
* 51 25
+ 1758 55
= 9427 9428
* 51 8
+ 343 55
= 9430 9431
all 9432
spec 74 51 1276
spec 9433 5 9434
spec 9429 8651 9435
subst 9408 9410 8715 9426 9436
refl 9275
law 9438
subst 9407 9273 8715 9437 9439
subst 9279 9280 9141 9405 9440
* 9136 1
+ 55 9396
= 9442 9443
spec 4866 9132 4867
spec 9444 8715 9445
subst 9138 9275 9141 9441 9446
subst 9138 9141 9063 9272 9447
* 9133 638
* 9136 8646
= 9450 9442
refl 9449
law 9452
subst 9451 638 8715 9041 9453
* 1 8646
= 8647 9455
= 770 1
+ 9132 51
+ 9135 51
= 9459 1
+ 51 1032
+ 1 9461
+ 5 447
+ 51 8
= 9463 9464
spec 34 1 1276
spec 33 51 9466
spec 9465 1032 9467
+ 1032 51
+ 1 9469
+ 1754 51
+ 5 9471
= 9472 8
+ 1754 1
+ 1 1754
= 9474 9475
spec 15 1032 1276
spec 9476 51 9477
refl 9470
law 9479
subst 9473 9469 9461 9478 9480
+ 9135 1
+ 5 9474
= 9482 9483
spec 22 1032 7993
spec 9484 51 9485
subst 9460 9470 9462 9481 9486
subst 9460 9462 9133 9468 9487
s 9132
= 1 9459
+ 9132 0
s 9491
+ 9135 0
s 9493
= 9494 193
add0 9132
law 9496
refl 9492
law 9498
subst 9495 9491 9132 9497 9499
addS 9132 0
law 9501
subst 9460 9492 9489 9500 9502
refl 9458
law 9504
subst 9490 9458 9489 9503 9505
= 770 193
= 231 1
* 3458 1
* 3512 5
= 9510 1
+ 55 469
+ 343 1863
= 9513 1
+ 1 469
+ 5 1863
= 9516 8
refl 9515
law 9518
subst 9517 469 1032 3393 9519
+ 1 1863
= 9513 9521
refl 9512
law 9523
subst 9522 55 1 8581 9524
subst 9514 9515 9132 9520 9525
spec 4862 1 4868
subst 9511 9512 9132 9526 9527
= 231 64
refl 251
law 9530
subst 9529 246 3458 4894 9531
subst 9508 9509 9132 9528 9532
refl 637
law 9534
subst 9507 251 9132 9533 9535
subst 9457 9489 9458 9506 9536
subst 9457 9458 9133 9488 9537
refl 639
law 9539
subst 9456 637 9133 9538 9540
subst 9131 9449 9134 9454 9541
subst 9131 9134 9063 9448 9542
refl 640
law 9544
subst 9130 639 9063 9543 9545
subst 8649 9064 8661 9129 9546
subst 8649 8661 644 9059 9547
gen 9548
gen 9549
gen 9550
gen 9551
mp 649 8645 9552
intro 9553
imp 618 7388
all 9555
imp 9556 89
all 9557
imp 9558 89
imp 204 9559
all 9560
spec 9560 1 1276
spec 92 1 1276
mp 92 9562 9563
intro 9564
imp 263 7388
all 9566
imp 9567 89
all 9568
imp 9569 89
imp 219 9570
imp 9560 9571
all 9572
= 7 0
imp 9574 89
all 9575
imp 9576 89
imp 9577 627
all 9578
imp 9579 89
all 9580
imp 9581 89
imp 97 9582
ind 9560
* 6 112
s 9585
* 9586 1
* 279 0
s 9588
= 9587 9589
imp 9590 89
all 9591
imp 9592 89
imp 9577 9593
all 9594
spec 9580 0 1276
spec 181 1 1276
imp 97 186
imp 361 9598
= 386 17
imp 9600 89
all 9601
imp 9602 89
imp 108 1335
imp 9603 9604
all 9605
spec 125 193 1276
spec 9606 0 9607
spec 9599 1 9608
mp 9577 9609 1276
mp 97 9610 4067
mp 180 9597 9611
intro 9612
dne 9613
intro 9614
gen 9615
mp 9595 9596 9616
intro 9617
intro 9618
mp 9583 9584 9619
spec 7322 5 7323
mp 102 9621 7325
mp 219 9622 1276
mp 204 1276 9623
= 7 223
imp 9625 89
all 9626
imp 9627 89
* 6803 17
s 9629
= 7398 9630
imp 9631 89
all 9632
imp 9633 89
imp 9628 9634
all 9635
imp 9636 89
all 9637
imp 9638 89
* 579 5
= 9640 7616
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
= 113 112
imp 9647 89
all 9648
imp 9649 89
* 693 5
= 9651 7628
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 7379 9658
imp 7554 9659
imp 6801 9660
imp 1223 9661
imp 6365 6847
imp 460 9663
all 9664
* 789 5
s 7654
= 9666 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 219 9674
imp 6928 9675
imp 9665 9676
imp 2019 9677
all 9678
= 59 794
imp 9680 89
all 9681
imp 9682 89
imp 563 9683
imp 460 9684
all 9685
* 822 5
* 6063 1
s 9688
= 9687 9689
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 219 9696
imp 574 9697
imp 9686 9698
imp 2072 9699
all 9700
all 9701
spec 595 112 1276
spec 9702 17 9703
spec 9679 17 9704
spec 9662 5 9705
mp 559 9706 1276
mp 570 9707 1276
spec 92 17 1276
mp 9650 9708 9709
mp 844 9710 1276
= 7 226
imp 9712 89
all 9713
imp 9714 89
* 7759 17
s 9716
= 7791 9717
imp 9718 89
all 9719
imp 9720 89
imp 9715 9721
all 9722
imp 9723 89
all 9724
imp 9725 89
= 7 893
imp 9727 89
all 9728
imp 9729 89
* 7072 1
* 7103 17
s 9732
= 9731 9733
imp 9734 89
all 9735
imp 9736 89
imp 9730 9737
all 9738
imp 9739 89
all 9740
imp 9741 89
* 127 9717
+ 9743 17
* 7759 9744
s 9745
= 7791 9746
imp 9747 89
all 9748
imp 9749 89
imp 9715 9750
all 9751
* 17 7616
+ 9753 1
spec 9740 9754 1276
* 822 1
= 9756 5
imp 9757 89
all 9758
imp 9759 89
s 7868
* 7452 9761
* 112 9761
+ 9763 5
* 6803 9764
s 9765
= 1 9746
* 7759 1
s 9768
* 127 9769
+ 9770 1
* 7759 9771
s 9772
* 7761 9769
= 9773 9774
* 7103 1
s 9776
* 5 9777
+ 9778 1
* 7103 9779
s 9780
* 7103 5
s 9782
* 9783 9777
= 9781 9784
all 9785
spec 606 6803 1276
spec 9786 112 9787
spec 9775 5 9788
refl 9766
law 9790
subst 9767 9766 9762 9789 9791
= 1 127
imp 9793 89
* 7761 9717
= 7791 9795
imp 9796 89
all 9797
imp 9798 89
* 7103 225
s 9800
= 9756 9801
imp 9802 89
all 9803
imp 9804 89
* 9801 5
= 9756 9806
imp 9807 89
all 9808
imp 9809 89
imp 9805 9810
= 7711 17
imp 9812 89
all 9813
imp 9814 89
= 7711 69
imp 9816 89
all 9817
imp 9818 89
imp 9815 9819
all 9820
* 193 362
s 9822
spec 480 9823 1276
spec 9821 7452 9824
spec 9811 9761 9825
= 7 225
imp 9827 89
all 9828
imp 9829 89
= 9731 9801
imp 9831 89
all 9832
imp 9833 89
imp 7788 9834
spec 9835 1 1276
spec 210 1 1276
spec 209 127 9837
spec 483 1 1276
spec 482 127 9839
mp 9715 9840 1276
mp 6210 9838 9841
mp 9794 9842 1276
mp 9830 9836 9843
mp 7795 9826 9844
mp 9799 1276 9845
intro 9846
* 7103 112
s 9848
* 9801 9849
= 9731 9850
imp 9851 89
all 9852
imp 9853 89
subst 1260 1 127 1276 1281
* 893 794
s 9856
* 9857 1
= 9858 5
imp 9859 89
all 9860
imp 9861 89
* 9761 7452
= 1 9795
* 7761 1
* 1 7761
= 9865 9866
spec 66 7452 1276
spec 9867 9761 9868
refl 9762
law 9870
subst 9864 9762 9863 9869 9871
* 6033 1
= 9873 9717
imp 9874 89
all 9875
imp 9876 89
= 9858 9849
imp 9878 89
all 9879
imp 9880 89
* 9849 5
= 9858 9882
imp 9883 89
all 9884
imp 9885 89
imp 9881 9886
* 1376 827
s 9888
* 9889 1
= 9890 17
imp 9891 89
all 9892
imp 9893 89
= 9890 69
imp 9895 89
all 9896
imp 9897 89
imp 9894 9898
all 9899
spec 480 6004 1276
spec 9900 9761 9901
spec 9887 7452 9902
* 6004 17
= 9904 9761
spec 9875 17 1276
mp 9905 9906 1276
intro 9907
mp 9877 9903 9908
subst 9862 9863 9762 9872 9909
subst 9854 127 1 9855 9910
mp 9799 1276 9911
intro 9912
mp 9794 9847 9913
intro 9914
dne 9915
subst 9760 9762 9766 9792 9916
intro 9917
gen 9918
mp 9752 9755 9919
intro 9920
mp 9742 1276 9921
intro 9922
gen 9923
mp 9643 1276 9924
intro 9925
dne 9926
mp 9726 1276 9927
intro 9928
gen 9929
mp 9646 9711 9930
intro 9931
dne 9932
mp 9639 1276 9933
intro 9934
gen 9935
mp 9558 9624 9936
intro 9937
dne 9938
intro 9939
intro 9940
gen 9941
mp 9573 9620 9942
mp 9561 9565 9943
intro 9944
intro 9945
gen 9946
gen 9947
mp 636 9554 9948
intro 9949
* 17 4658
+ 9951 5
* 112 9952
s 9953
= 9954 1
* 17 17
* 5 9956
* 1 9957
+ 4871 8673
+ 9958 9959
+ 51 9960
s 548
* 9962 4658
= 1 9963
= 9963 1
+ 51 8673
+ 51 4871
* 9966 9967
+ 51 8651
* 9969 4693
= 9970 1
+ 9958 8673
+ 9967 9972
* 5 8654
+ 9974 8651
+ 4693 9975
= 9976 1
+ 4871 9972
+ 51 9978
+ 4692 9975
+ 51 9980
= 9981 447
+ 9974 1
+ 4692 9983
+ 4692 1
+ 9974 9985
= 9984 9986
+ 4697 8
+ 5 4698
= 9988 9989
all 9990
spec 34 4871 1276
spec 9991 9958 9992
spec 9987 8673 9993
refl 9979
law 9995
subst 9982 9978 9960 9994 9996
+ 4693 1
+ 51 9985
= 9998 9999
+ 1789 1
= 10001 9464
all 10002
spec 23 51 1276
spec 10003 4871 10004
spec 10000 9972 10005
subst 9977 9979 9961 9997 10006
* 51 9967
* 8673 9967
+ 10008 10009
* 51 4693
* 8651 4693
+ 10011 10012
= 10013 1
+ 9967 10009
+ 4693 10012
= 10016 9998
= 10012 1
+ 8673 9958
+ 8651 1
+ 1 8651
= 10020 10021
spec 15 8673 1276
spec 10022 9958 10023
* 8673 4871
+ 8958 10025
* 8651 51
* 8651 4692
+ 10027 10028
= 10029 1
+ 8673 10025
+ 8651 10028
= 10032 10020
= 10028 1
* 1 9956
* 5 10035
* 5 8653
* 17 10037
= 10038 1
* 64 9956
spec 8967 9956 8968
* 59 9956
* 69 8653
* 1 8653
= 10043 10044
= 70 4871
spec 66 5 1276
spec 10046 1 10047
refl 10042
law 10049
subst 10045 59 64 10048 10050
= 1 10043
* 148 1
* 112 59
= 10053 10054
all 10055
spec 86 5 1276
spec 10056 1 10057
spec 84 9956 10058
subst 10052 10042 10036 10059 10050
subst 10039 10042 10040 10051 10060
subst 10039 10040 9958 10041 10061
* 17 4871
* 5 10063
* 112 4692
* 17 10065
= 10066 70
= 10065 1
* 4871 17
* 4692 1
* 5 469
= 10070 10071
spec 85 17 3386
spec 10072 17 10073
* 70 17
* 148 112
= 10076 1032
= 469 1032
spec 66 17 1276
spec 10078 1 10079
refl 10075
law 10081
subst 10077 70 4871 10080 10082
= 1 10076
spec 8897 1 8898
spec 10055 17 10085
subst 10084 10075 10063 10086 10082
subst 10068 10075 10069 10083 10087
subst 10068 10069 10035 10074 10088
refl 10064
law 10090
subst 10067 10063 10035 10089 10091
* 17 469
= 8985 10093
spec 10056 17 10057
spec 10094 4871 10095
subst 10034 10064 10036 10092 10096
subst 10034 10036 9958 10062 10097
refl 10031
law 10099
subst 10033 10025 9958 10098 10100
+ 1 10028
= 10029 10102
spec 53 8673 1276
refl 10026
law 10105
subst 10103 8958 8673 10104 10106
subst 10030 10031 10019 10101 10107
* 8651 447
+ 10027 8985
= 10109 10110
* 8675 8
* 8675 5
+ 10113 8894
= 10112 10114
all 10115
spec 74 8673 1276
spec 10116 51 10117
spec 10111 4871 10118
subst 10018 10026 10019 10108 10119
subst 10018 10019 9972 10024 10120
refl 10015
law 10122
subst 10017 10009 9972 10121 10123
+ 1 10012
= 10013 10125
= 10011 1
* 51 51
* 51 4871
+ 10128 10129
* 51 4692
+ 10128 10131
= 10132 1
+ 51 10129
+ 51 10131
= 10135 447
spec 56 4871 1276
refl 10134
law 10138
subst 10136 10129 4871 10137 10139
+ 1 10131
= 10132 10141
spec 56 51 1276
refl 10130
law 10144
subst 10142 10128 51 10143 10145
subst 10133 10134 9967 10140 10146
* 51 447
+ 10128 55
= 10148 10149
spec 9433 51 9434
spec 10150 4871 10151
subst 10127 10130 9967 10147 10152
refl 10010
law 10154
subst 10126 10008 9967 10153 10155
subst 10014 10015 9973 10124 10156
* 9969 1
+ 55 8985
= 10158 10159
spec 4866 8673 4867
spec 10160 9967 10161
subst 9971 10010 9973 10157 10162
subst 9971 9973 9961 10007 10163
* 9966 597
* 9969 4658
= 10166 10158
= 4658 1
+ 4871 51
+ 1 4692
= 9985 10170
spec 15 4871 1276
spec 10171 51 10172
s 4871
= 1 4696
= 4696 1
+ 4871 0
s 10177
= 4716 193
add0 4871
law 10180
refl 10178
law 10182
subst 10179 10177 4871 10181 10183
addS 4871 0
law 10185
subst 10176 10178 10174 10184 10186
refl 10169
law 10188
subst 10175 10169 10174 10187 10189
= 4658 193
refl 597
law 10192
subst 10191 70 4871 10080 10193
subst 10168 10174 10169 10190 10194
subst 10168 10169 9967 10173 10195
refl 10165
law 10197
subst 10167 597 9967 10196 10198
* 1 4658
= 9963 10200
= 9962 1
+ 8673 51
spec 10022 51 10023
s 8673
+ 8651 51
= 1 10206
= 10206 1
+ 8673 0
s 10209
+ 8651 0
s 10211
= 10212 193
add0 8673
law 10214
refl 10210
law 10216
subst 10213 10209 8673 10215 10217
addS 8673 0
law 10219
subst 10208 10210 10205 10218 10220
refl 10203
law 10222
subst 10207 10203 10205 10221 10223
= 9962 193
spec 10078 5 10079
refl 602
law 10227
subst 10225 69 8673 10226 10228
subst 10202 10205 10203 10224 10229
subst 10202 10203 9966 10204 10230
refl 603
law 10232
subst 10201 602 9966 10231 10233
subst 9965 10165 9968 10199 10234
subst 9965 9968 9961 10164 10235
subst 9964 603 9961 10236 10233
+ 9960 51
+ 4692 8651
+ 9974 10239
+ 10240 51
= 10241 1
+ 51 9959
+ 9958 10243
+ 9974 447
+ 51 9983
= 10245 10246
* 17 8678
+ 10248 8
+ 10248 1
+ 5 10250
= 10249 10251
all 10252
spec 34 9958 1276
spec 10253 51 10254
spec 10247 9959 10255
+ 9959 51
+ 9958 10257
+ 10239 51
+ 9974 10259
= 10260 9983
= 10259 1
+ 4871 9966
+ 4692 447
= 10264 9999
spec 9991 51 9992
spec 10265 8673 10266
+ 4871 10203
+ 4692 10206
= 10269 9985
refl 10268
law 10271
subst 10270 10203 9966 10204 10272
+ 10239 1
+ 4692 10020
= 10274 10275
+ 4697 5
+ 10277 1
= 10278 9988
all 10279
spec 23 4871 1276
spec 10280 8673 10281
spec 10276 51 10282
subst 10262 10268 10263 10273 10283
subst 10262 10263 10243 10267 10284
refl 10258
law 10286
subst 10261 10257 10243 10285 10287
+ 10240 1
+ 9974 10274
= 10289 10290
+ 10248 5
+ 10292 1
= 10293 10249
all 10294
spec 23 9958 1276
spec 10295 9959 10296
spec 10291 51 10297
subst 10242 10258 10244 10288 10298
subst 10242 10244 9961 10256 10299
s 9960
= 1 10241
+ 9960 0
s 10303
+ 10240 0
s 10305
= 10306 193
add0 9960
law 10308
refl 10304
law 10310
subst 10307 10303 9960 10309 10311
addS 9960 0
law 10313
subst 10242 10304 10301 10312 10314
refl 10238
law 10316
subst 10302 10238 10301 10315 10317
= 9954 193
= 9953 1
* 1 8673
+ 10321 5
+ 1 10322
* 17 10323
* 5 8651
+ 10325 17
+ 5 10326
* 112 10327
= 10328 1
* 17 10322
+ 70 10330
* 112 10326
+ 148 10332
= 10333 1
+ 4871 10330
+ 4692 10332
= 10336 9985
= 10332 1
* 17 10321
+ 10339 69
* 112 10325
+ 10341 548
= 10342 1
+ 9958 69
+ 9974 548
= 10345 9983
refl 10344
law 10347
subst 10346 69 8673 10226 10348
+ 1 548
= 10342 10350
= 10341 1
* 17 8673
* 1 10353
* 5 9330
= 10355 59
= 9330 1
* 8673 17
spec 10094 17 10095
* 69 17
= 9336 1032
refl 10360
law 10362
subst 10361 69 8673 10226 10363
= 1 9336
* 548 1
* 112 70
= 10366 10367
spec 8897 5 8898
spec 10368 17 10369
subst 10365 10360 10353 10370 10363
subst 10357 10360 10358 10364 10371
subst 10357 10358 9957 10359 10372
refl 10354
law 10374
subst 10356 10353 9957 10373 10375
* 4871 8673
spec 10072 8673 10073
* 70 8673
* 148 8651
= 10380 8652
refl 10379
law 10382
subst 10381 70 4871 10080 10383
= 1 10380
spec 10055 8673 10085
subst 10385 10379 10339 10386 10383
subst 10352 10379 10377 10384 10387
subst 10352 10377 10354 10378 10388
subst 10352 10354 9958 10376 10389
refl 10340
law 10391
subst 10351 10339 9958 10390 10392
subst 10343 10344 9972 10349 10393
+ 10325 1
* 112 10395
+ 10341 469
= 10396 10397
spec 8867 10321 8868
spec 10398 5 10399
subst 10338 10340 9972 10394 10400
refl 10335
law 10402
subst 10337 10330 9972 10401 10403
+ 1 10332
= 10333 10405
refl 10331
law 10407
subst 10406 70 4871 10080 10408
subst 10334 10335 9978 10404 10409
spec 8867 1 8868
spec 8060 10322 10411
subst 10329 10331 9978 10410 10412
subst 10329 9978 9960 9994 10413
= 9953 469
= 9952 1
+ 10322 1
+ 10326 5
= 10418 1
+ 10321 13
+ 10325 8
+ 5 10395
= 10421 10422
* 17 8675
+ 10424 8
+ 10424 1
+ 5 10426
= 10425 10427
all 10428
spec 34 10321 1276
spec 10429 1 10430
spec 10423 5 10431
+ 10321 8
+ 10325 18
= 10434 10395
refl 10433
law 10436
subst 10435 8 13 8242 10437
+ 10326 1
+ 10325 25
= 10439 10440
+ 10424 5
+ 10442 1
= 10443 10425
all 10444
spec 23 10321 1276
spec 10445 5 10446
spec 10441 1 10447
subst 10419 10433 10420 10438 10448
subst 10419 10420 10323 10432 10449
= 9952 13
= 9951 1
* 5 9967
* 17 4693
= 10454 1
+ 5 10321
spec 1793 10321 1794
* 5 4871
+ 8044 10458
* 17 4692
+ 8047 10460
= 10461 1
+ 5 10458
+ 17 10460
= 10464 25
= 10460 1
* 64 17
spec 8967 17 8968
* 59 17
* 69 112
= 10470 1032
refl 10469
law 10472
subst 10471 59 64 10048 10473
= 1 10470
spec 84 17 10058
subst 10475 10469 10458 10476 10473
subst 10466 10469 10467 10474 10477
subst 10466 10467 10321 10468 10478
refl 10463
law 10480
subst 10465 10458 10321 10479 10481
+ 1 10460
= 10461 10483
refl 10459
law 10485
subst 10484 8044 5 3151 10486
subst 10462 10463 10456 10482 10487
spec 8076 4871 8077
subst 10455 10459 10456 10488 10489
subst 10455 10456 10322 10457 10490
= 9951 70
refl 598
law 10493
subst 10492 597 9967 10196 10494
subst 10452 10453 10322 10491 10495
refl 599
law 10497
subst 10451 598 10322 10496 10498
subst 10416 10417 10323 10450 10499
refl 600
law 10501
subst 10415 599 10323 10500 10502
subst 10320 10324 9960 10414 10503
refl 601
law 10505
subst 10319 600 9960 10504 10506
subst 9955 10301 10238 10318 10507
subst 9955 10238 9961 10300 10508
subst 9955 9961 603 10237 10509
gen 10510
gen 10511
gen 10512
mp 607 9950 10513
intro 10514
* 5380 5
* 6004 1
s 10517
= 10516 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
= 58 225
imp 10526 89
all 10527
spec 6800 193 1276
spec 451 1 1276
mp 451 10529 10530
= 113 127
imp 10532 89
all 10533
imp 10534 89
imp 740 186
imp 6656 10536
spec 9606 17 9607
spec 10537 112 10538
+ 193 5
= 10540 17
spec 616 5 1276
+ 6 17
= 10543 1
+ 51 13
+ 168 5
= 1 10546
= 10546 1
+ 3456 5
= 10549 1
+ 51 18
= 10551 447
refl 9464
law 10553
subst 10552 8 13 8242 10554
+ 3456 1
+ 51 25
= 10556 10557
spec 10003 5 10004
spec 10558 1 10559
subst 10550 9464 10545 10555 10560
= 10546 13
refl 7
law 10563
subst 10562 6 1789 1823 10564
subst 10548 10001 10545 10561 10565
subst 10547 7 10545 10566 10564
+ 447 5
spec 10003 1 10004
spec 10002 5 10569
= 10543 42
= 6 1
spec 15 1 1276
spec 14 51 10573
= 1 1792
= 1792 1
+ 1 0
s 10577
= 1800 193
add0 1
law 10580
refl 10578
law 10582
subst 10579 10577 1 10581 10583
addS 1 0
law 10585
subst 10576 10578 193 10584 10586
refl 4703
law 10588
subst 10575 4703 193 10587 10589
subst 10572 4703 447 10574 10590
refl 10540
law 10592
subst 10571 193 447 10591 10593
subst 10544 10568 10545 10570 10594
subst 10544 10545 7 10567 10595
subst 10544 7 17 1276 10596
mp 10541 10542 10597
intro 10598
mp 618 10539 10599
mp 10535 10600 1276
mp 7379 10531 10601
* 6950 5
s 9873
= 10603 10604
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
* 5380 1
* 5379 5379
* 5379 10613
s 10614
= 10612 10615
imp 10616 89
all 10617
= 447 5379
imp 10619 89
all 10620
imp 10621 89
spec 546 575 1276
= 447 231
imp 10624 89
all 10625
imp 10626 89
imp 460 10627
imp 7562 10628
spec 467 168 1276
spec 10629 225 10630
mp 7558 10631 7593
mp 2019 10632 1276
mp 10622 10623 10633
* 226 794
s 10635
* 10636 5
s 9858
= 10637 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
* 223 6949
* 4621 10646
+ 10647 5
* 6950 10648
= 10649 10604
imp 10650 89
all 10651
imp 10652 89
* 246 5379
* 2676 10654
+ 10655 1
spec 10643 10656 1276
* 5380 10656
* 6004 10655
s 10659
= 10658 10660
spec 10651 10655 1276
= 10649 1
* 5380 10655
+ 10664 10612
* 6950 10647
+ 10666 10603
= 10667 1
+ 10664 10615
* 6949 6949
* 6949 10670
s 10671
+ 10666 10672
= 10673 1
* 692 10655
s 10675
+ 10664 10676
* 5942 10647
s 10678
+ 10666 10679
= 10680 1
+ 5380 692
* 10682 10655
s 10683
+ 6950 5942
* 10685 10647
s 10686
* 1 10647
s 10688
= 10687 10689
= 1 6033
= 6033 1
+ 246 168
* 10693 362
s 10694
+ 223 246
* 10696 698
s 10697
= 10698 1
+ 5379 692
s 10700
= 1 10685
+ 6950 1
+ 6949 1
s 10704
= 10703 10705
spec 11 5379 1276
spec 10706 692 10707
refl 10682
law 10709
subst 10702 10682 10701 10708 10710
= 10698 193
* 10696 1
+ 234 251
= 10713 10714
+ 226 5
* 10716 1
* 226 1
+ 10718 59
= 10717 10719
all 10720
spec 80 246 1276
spec 10721 168 10722
spec 10715 362 10723
refl 10695
law 10725
subst 10712 10694 10700 10724 10726
subst 10699 10701 10682 10711 10727
s 3276
= 6033 10729
+ 246 17
s 10731
= 1 10696
addS 246 17
law 10734
refl 10693
law 10736
subst 10733 10693 10732 10735 10737
= 226 193
+ 223 112
= 1 10740
refl 10731
law 10742
subst 10741 10731 127 1276 10743
refl 223
law 10745
subst 10739 127 10731 10744 10746
subst 8213 10732 10693 10738 10747
refl 6004
law 10749
subst 10730 223 10693 10748 10750
subst 10692 10695 10682 10728 10751
subst 10691 6004 10682 10752 10750
refl 10684
law 10754
subst 10690 10682 6004 10753 10755
+ 10664 10675
s 10757
+ 10666 10678
s 10759
= 10760 193
= 1 10686
* 10685 1
* 6950 1
* 5942 1
+ 10764 10765
= 10763 10766
+ 10636 5
* 10768 1
* 10636 1
+ 10770 59
= 10769 10771
all 10772
spec 80 5380 1276
spec 10773 692 10774
spec 10767 10655 10775
refl 10683
law 10777
subst 10762 10683 10757 10776 10778
refl 10758
law 10780
subst 10761 10757 10683 10779 10781
addS 10664 10675
law 10783
subst 10681 10758 10684 10782 10784
subst 10681 10684 10660 10756 10785
+ 10666 193
= 10673 10787
= 1 10678
= 10678 1
* 168 2676
* 362 10654
* 10791 10792
* 698 10646
* 1 10794
= 10795 10671
* 246 4621
= 1 10797
= 10797 1
* 168 5
* 246 10800
* 246 17
* 223 10802
= 10803 234
refl 10801
law 10805
subst 10804 10800 362 1276 10806
+ 10325 4692
+ 8673 10808
+ 5 10809
= 1 10803
= 10803 1
+ 5 8673
* 3458 10813
* 3512 8656
= 10815 1
+ 10813 10808
+ 8656 1
+ 17 10020
= 10818 10819
spec 7950 8673 7951
spec 10820 10808 10821
* 51 10813
* 112 10813
+ 10823 10824
* 51 8656
* 127 8656
+ 10826 10827
= 10828 1
+ 10813 10824
+ 8656 10827
= 10831 10818
= 10827 1
+ 4692 10325
spec 4700 10325 4701
* 112 8673
+ 148 10836
* 127 8651
+ 146 10838
= 10839 1
+ 4692 10836
+ 4697 10838
= 10842 4698
= 10838 1
* 5 548
* 17 3058
= 10846 70
refl 10845
law 10848
subst 10847 548 8651 9037 10849
* 4692 17
* 4697 1
* 17 2479
= 10852 10853
spec 10056 112 10057
spec 10854 17 10855
* 148 17
* 146 112
= 10858 1032
refl 10857
law 10860
subst 10859 148 4692 4705 10861
= 1 10858
* 146 1
* 127 70
= 10864 10865
spec 3405 5 3406
spec 10866 17 10867
subst 10863 10857 10836 10868 10861
subst 10844 10857 10851 10862 10869
subst 10844 10851 10845 10856 10870
subst 10844 10845 10325 10850 10871
refl 10841
law 10873
subst 10843 10836 10325 10872 10874
+ 1 10838
= 10839 10876
refl 10837
law 10878
subst 10877 148 4692 4705 10879
subst 10840 10841 10834 10875 10880
* 127 25
+ 146 2479
= 10882 10883
* 225 8
+ 3401 1980
= 10885 10886
all 10887
spec 74 112 1276
spec 10888 5 10889
spec 10884 8673 10890
subst 10833 10837 10834 10881 10891
subst 10833 10834 10808 10835 10892
refl 10830
law 10894
subst 10832 10824 10808 10893 10895
+ 1 10827
= 10828 10897
= 10826 1
* 51 8673
+ 343 10900
+ 1758 9409
= 10902 1
+ 5 10900
+ 17 9409
= 10905 25
spec 56 8673 1276
refl 10904
law 10908
subst 10906 10900 8673 10907 10909
+ 1 9409
= 10902 10911
refl 10901
law 10913
subst 10912 343 5 1816 10914
subst 10903 10904 10813 10910 10915
spec 9429 8673 9435
subst 10899 10901 10813 10916 10917
refl 10825
law 10919
subst 10898 10823 10813 10918 10920
subst 10829 10830 10817 10896 10921
spec 4862 10813 4868
subst 10816 10825 10817 10922 10923
subst 10816 10817 10810 10822 10924
* 3458 10800
* 3512 10802
= 10927 4860
= 10802 1
* 3456 5
* 3458 17
= 10931 1
+ 343 69
+ 1758 548
= 10934 1
+ 5 69
+ 17 548
= 10937 25
refl 10936
law 10939
subst 10938 69 8673 10226 10940
= 10934 10350
refl 10933
law 10943
subst 10942 343 5 1816 10944
subst 10935 10936 10813 10941 10945
= 9509 9512
spec 4866 17 4867
spec 10947 5 10948
subst 10932 10933 10813 10946 10949
= 10802 4871
refl 10800
law 10952
subst 10951 168 3456 3502 10953
subst 10929 10930 10813 10950 10954
refl 10926
law 10956
subst 10928 10800 10813 10955 10957
* 1 10802
= 10803 10959
subst 10960 246 3458 4894 10806
subst 10812 10926 10814 10958 10961
subst 10812 10814 10810 10925 10962
subst 10811 10801 10810 10963 10806
* 3456 4839
+ 17 4697
* 3458 10966
= 10967 1
+ 8673 10325
+ 4839 10969
+ 8651 10424
+ 10966 10971
= 10972 1
+ 4692 10969
+ 5 10974
+ 4697 10971
+ 17 10976
= 10977 25
= 10976 1
+ 8673 10834
+ 4697 10424
+ 8651 10981
= 10982 10020
refl 10980
law 10984
subst 10983 10834 10808 10835 10985
+ 4697 10020
+ 8651 4698
= 10987 10988
+ 901 8
+ 901 1
+ 5 10991
= 10990 10992
all 10993
spec 34 4692 1276
spec 10994 8673 10995
spec 10989 10325 10996
subst 10979 10980 10809 10986 10997
refl 10975
law 10999
subst 10978 10974 10809 10998 11000
+ 10966 1
+ 17 4698
= 11002 11003
spec 7950 4692 7951
spec 11004 10969 11005
subst 10973 10975 10810 11001 11006
* 51 4839
* 17 4839
+ 11008 11009
* 51 10966
* 112 10966
+ 11011 11012
= 11013 1
+ 4839 11009
+ 10966 11012
= 11016 11002
= 11012 1
+ 69 10460
* 112 4697
+ 548 11020
= 11021 1
+ 8673 10460
+ 8651 11020
= 11024 10020
= 11020 1
* 8673 112
spec 10094 112 10095
* 548 127
= 11029 3390
refl 10470
law 11031
subst 11030 69 8673 10226 11032
= 1 11029
spec 10368 112 10369
subst 11034 10470 10460 11035 11032
subst 11026 10470 11027 11033 11036
subst 11026 11027 10325 11028 11037
refl 11023
law 11039
subst 11025 10460 10325 11038 11040
+ 1 11020
= 11021 11042
refl 11019
law 11044
subst 11043 69 8673 10226 11045
subst 11022 11023 10969 11041 11046
* 112 25
+ 548 469
= 11048 11049
spec 8867 5 8868
spec 11050 4692 11051
subst 11018 11019 10969 11047 11052
refl 11015
law 11054
subst 11017 11009 10969 11053 11055
+ 1 11012
= 11013 11057
= 11011 1
+ 343 10131
* 51 4697
+ 1758 11061
= 11062 1
+ 5 10131
+ 17 11061
= 11065 25
spec 56 4692 1276
refl 11064
law 11068
subst 11066 10131 4692 11067 11069
+ 1 11061
= 11062 11071
refl 11060
law 11073
subst 11072 343 5 1816 11074
subst 11063 11064 4839 11070 11075
spec 9429 4692 9435
subst 11059 11060 4839 11076 11077
refl 11010
law 11079
subst 11058 11008 4839 11078 11080
subst 11014 11015 10970 11056 11081
spec 10947 4839 10948
subst 10968 11010 10970 11082 11083
subst 10968 10970 10810 11007 11084
* 3456 2676
* 3458 4621
= 11087 9509
refl 11086
law 11089
subst 11088 2676 4839 4898 11090
* 1 4621
= 10797 11092
refl 10791
law 11094
subst 11093 168 3456 3502 11095
subst 10799 11086 10965 11091 11096
subst 10799 10965 10810 11085 11097
subst 10799 10810 10801 10964 11098
subst 10799 10801 5379 10807 11099
subst 10798 10791 5379 11100 11095
* 6949 1
= 11102 10671
= 1 10794
= 10794 1
* 362 246
* 11106 5379
* 698 223
* 11108 6949
* 1 6949
= 11109 11110
* 698 1
= 11112 3276
spec 66 362 1276
spec 11113 246 11114
refl 11107
law 11116
subst 11111 11106 5379 11115 11117
= 1 11109
* 11108 1
* 698 234
= 11120 11121
* 794 5
* 11123 1
* 794 59
= 11124 11125
all 11126
spec 86 362 1276
spec 11127 246 11128
spec 11122 5379 11129
subst 11119 11107 10792 11130 11117
subst 11105 11107 10613 11118 11131
refl 10792
law 11133
subst 11104 10792 10613 11132 11134
refl 10614
law 11136
subst 11103 10613 10792 11135 11137
subst 10796 5379 10791 11101 11138
* 4621 1
* 5942 11140
* 10797 11112
= 11141 11142
* 5988 59
* 794 1
* 231 11145
= 11144 11146
all 11147
* 4176 59
* 1005 70
= 11149 11150
all 11151
all 11152
spec 554 168 1276
spec 11153 362 11154
spec 11148 2676 11155
spec 11143 10654 11156
subst 10790 10793 10614 11139 11157
refl 10675
law 11159
subst 10789 10675 10614 11158 11160
refl 10669
law 11162
subst 10788 10614 10675 11161 11163
subst 10674 10677 10660 10786 11164
+ 10666 1
= 10667 11166
refl 10665
law 11168
subst 11167 10612 10615 1276 11169
subst 10668 10669 10660 11165 11170
+ 10647 1
* 6950 11172
+ 10666 10764
= 11173 11174
* 10636 8
+ 10637 10770
= 11176 11177
all 11178
spec 74 5380 1276
spec 11179 10655 11180
spec 11175 1 11181
subst 10663 10665 10660 11171 11182
mp 10661 10662 11183
intro 11184
mp 10653 10657 11185
intro 11186
mp 10645 1276 11187
intro 11188
gen 11189
mp 10618 10634 11190
intro 11191
dne 11192
mp 10611 1276 11193
intro 11194
gen 11195
mp 10528 10602 11196
intro 11197
dne 11198
mp 10525 1276 11199
intro 11200
gen 11201
mp 218 1276 11202
intro 11203
dne 11204
intro 11205
intro 11206
intro 11207
intro 11208
gen 11209
gen 11210
gen 11211
gen 11212
mp 596 10515 11213
intro 11214
* 3058 69
= 11216 1
* 112 83
* 112 69
* 127 11219
= 11220 1
* 112 8966
* 146 148
= 1 11223
spec 10866 70 10867
refl 550
law 11226
subst 11224 550 11222 11225 11227
= 11220 2479
= 11219 1
* 17 148
= 1 11231
= 11231 1
= 11231 70
refl 8966
law 11235
subst 11234 70 4871 10080 11236
subst 11233 10458 10321 10479 11237
subst 11232 8966 10321 11238 11236
* 17 64
= 10836 1
* 1 69
= 10845 59
refl 11242
law 11244
subst 11243 69 8673 10226 11245
* 4871 5
spec 10072 5 10073
* 70 5
= 10857 4871
refl 11249
law 11251
subst 11250 70 4871 10080 11252
= 1 10857
spec 10055 5 10085
subst 11254 11249 11240 11255 11252
subst 11241 11249 11247 11253 11256
subst 11241 11247 11242 11248 11257
subst 11241 11242 10321 11246 11258
= 11219 469
refl 83
law 11261
subst 11260 59 64 10048 11262
subst 11230 11240 10321 11259 11263
subst 11230 10321 8966 11239 11264
refl 11218
law 11266
subst 11229 83 8966 11265 11267
subst 11221 11222 550 11228 11268
spec 9345 59 9346
subst 11217 11218 550 11269 11270
gen 11271
gen 11272
gen 11273
gen 11274
mp 555 11215 11275
intro 11276
spec 537 1 1276
mp 460 11278 1276
* 168 1
* 17 9956
s 11281
= 11280 11282
imp 11283 89
all 11284
imp 11285 89
s 59
* 6 11287
= 11288 541
spec 11284 11287 1276
s 64
* 193 11291
* 1 1
* 1 11293
s 11294
= 11292 11295
subst 3372 5 193 1276 3374
* 6 5
s 11298
* 5621 11299
= 11300 1
+ 11293 11294
+ 11293 11302
+ 11293 11303
+ 1 11304
+ 1 11305
+ 1 11306
+ 51 11307
+ 51 11308
* 193 193
* 193 11310
s 11311
* 6 6
* 6 11313
s 11314
= 1 11315
= 11315 1
+ 11308 51
+ 539 540
+ 539 11319
+ 539 11320
+ 5 11321
+ 5 11322
+ 5 11323
+ 51 11324
+ 11325 51
= 11326 1
+ 11307 51
+ 51 11328
+ 11324 51
+ 51 11330
= 11331 447
= 11330 1
+ 51 11306
+ 1 11334
spec 9465 11306 9467
+ 11306 51
+ 1 11337
+ 11323 51
+ 5 11339
= 11340 8
= 11339 1
+ 51 11305
+ 1 11343
spec 9465 11305 9467
+ 11305 51
+ 1 11346
+ 11322 51
+ 5 11348
= 11349 8
= 11348 1
+ 51 11304
+ 1 11352
spec 9465 11304 9467
+ 11304 51
+ 1 11355
+ 11321 51
+ 5 11357
= 11358 8
= 11357 1
+ 51 11303
+ 11293 11361
+ 539 447
+ 539 1
+ 51 11364
= 11363 11365
+ 9956 8
+ 9956 1
+ 5 11368
= 11367 11369
all 11370
spec 34 11293 1276
spec 11371 51 11372
spec 11366 11303 11373
+ 11303 51
+ 11293 11375
+ 11320 51
+ 539 11377
= 11378 11364
= 11377 1
+ 51 11302
+ 11293 11381
spec 11366 11302 11373
+ 11302 51
+ 11293 11384
+ 11319 51
+ 539 11386
= 11387 11364
= 11386 1
+ 51 11294
+ 11293 11390
spec 11366 11294 11373
+ 11294 51
+ 11293 11393
+ 540 51
+ 539 11395
= 11396 11364
+ 540 1
+ 1 540
= 11398 11399
spec 15 11294 1276
spec 11400 51 11401
refl 11394
law 11403
subst 11397 11393 11390 11402 11404
+ 11319 1
+ 539 11398
= 11406 11407
+ 9956 5
+ 11409 1
= 11410 11367
all 11411
spec 23 11293 1276
spec 11412 11294 11413
spec 11408 51 11414
subst 11389 11394 11391 11405 11415
subst 11389 11391 11381 11392 11416
refl 11385
law 11418
subst 11388 11384 11381 11417 11419
+ 11320 1
+ 539 11406
= 11421 11422
spec 11412 11302 11413
spec 11423 51 11424
subst 11380 11385 11382 11420 11425
subst 11380 11382 11361 11383 11426
refl 11376
law 11428
subst 11379 11375 11361 11427 11429
+ 11321 1
+ 539 11421
= 11431 11432
spec 11412 11303 11413
spec 11433 51 11434
subst 11360 11376 11362 11430 11435
subst 11360 11362 11352 11374 11436
refl 11356
law 11438
subst 11359 11355 11352 11437 11439
+ 11322 1
+ 5 11431
= 11441 11442
spec 22 11304 7993
spec 11443 51 11444
subst 11351 11356 11353 11440 11445
subst 11351 11353 11343 11354 11446
refl 11347
law 11448
subst 11350 11346 11343 11447 11449
+ 11323 1
+ 5 11441
= 11451 11452
spec 22 11305 7993
spec 11453 51 11454
subst 11342 11347 11344 11450 11455
subst 11342 11344 11334 11345 11456
refl 11338
law 11458
subst 11341 11337 11334 11457 11459
+ 11324 1
+ 5 11451
= 11461 11462
spec 22 11306 7993
spec 11463 51 11464
subst 11333 11338 11335 11460 11465
subst 11333 11335 11308 11336 11466
refl 11329
law 11468
subst 11332 11328 11308 11467 11469
+ 11325 1
+ 51 11461
= 11471 11472
spec 10003 11307 10004
spec 11473 51 11474
subst 11327 11329 11309 11470 11475
s 11308
= 1 11326
+ 11308 0
s 11479
+ 11325 0
s 11481
= 11482 193
add0 11308
law 11484
refl 11480
law 11486
subst 11483 11479 11308 11485 11487
addS 11308 0
law 11489
subst 11327 11480 11477 11488 11490
refl 11318
law 11492
subst 11478 11318 11477 11491 11493
= 11315 193
= 11314 1
+ 1 11293
+ 1 11497
+ 51 11498
* 447 11499
+ 5 539
+ 5 11501
+ 51 11502
* 1789 11503
= 11504 1
+ 1 11303
+ 11499 11506
+ 5 11320
+ 11503 11508
= 11509 1
+ 11498 11506
+ 51 11511
+ 11502 11508
+ 51 11513
= 11514 447
= 11513 1
+ 11497 11506
+ 1 11517
+ 11501 11508
+ 5 11519
= 11520 8
= 11519 1
+ 11293 11506
+ 1 11523
+ 539 11508
+ 5 11525
= 11526 8
+ 539 8
+ 5 11364
= 11528 11529
spec 11371 1 11372
spec 11530 11303 11531
refl 11524
law 11533
subst 11527 11523 11305 11532 11534
+ 11501 1
= 11536 11529
spec 22 11293 7993
spec 11537 11506 11538
subst 11522 11524 11306 11535 11539
refl 11518
law 11541
subst 11521 11517 11306 11540 11542
+ 11502 1
+ 5 11536
= 11544 11545
spec 22 11497 7993
spec 11546 11506 11547
subst 11516 11518 11307 11543 11548
refl 11512
law 11550
subst 11515 11511 11307 11549 11551
+ 11503 1
+ 51 11544
= 11553 11554
spec 10003 11498 10004
spec 11555 11506 11556
subst 11510 11512 11308 11552 11557
* 51 11499
* 1 11499
+ 11559 11560
* 51 11503
* 5 11503
+ 11562 11563
= 11564 1
+ 11499 11560
+ 11503 11563
= 11567 11553
= 11563 1
* 1 11498
+ 52 11570
* 5 11502
+ 8044 11572
= 11573 1
+ 1 11570
+ 5 11572
= 11576 8
= 11572 1
* 1 11497
+ 11293 11579
* 5 11501
+ 539 11581
= 11582 11364
* 5 8
+ 539 59
= 11584 11585
spec 73 1 8097
spec 11586 11293 11587
refl 11580
law 11589
subst 11583 11579 11302 11588 11590
spec 11586 11497 11587
subst 11578 11580 11303 11591 11592
refl 11575
law 11594
subst 11577 11570 11303 11593 11595
+ 1 11572
= 11573 11597
refl 11571
law 11599
subst 11598 52 1 8105 11600
subst 11574 11575 11506 11596 11601
spec 8112 11498 8113
subst 11569 11571 11506 11602 11603
refl 11566
law 11605
subst 11568 11560 11506 11604 11606
+ 1 11563
= 11564 11608
= 11562 1
* 51 11498
+ 10128 11611
* 51 11502
+ 10128 11613
= 11614 1
+ 51 11611
+ 51 11613
= 11617 447
= 11613 1
* 51 11497
+ 55 11620
* 51 11501
+ 343 11622
= 11623 1
+ 1 11620
+ 5 11622
= 11626 8
= 11622 1
* 51 11293
+ 55 11629
* 51 539
+ 343 11631
= 11632 1
+ 1 11629
+ 5 11631
= 11635 8
spec 56 11293 1276
refl 11634
law 11638
subst 11636 11629 11293 11637 11639
+ 1 11631
= 11632 11641
refl 11630
law 11643
subst 11642 55 1 8581 11644
subst 11633 11634 11497 11640 11645
spec 9433 1 9434
spec 9432 11293 11647
subst 11628 11630 11497 11646 11648
refl 11625
law 11650
subst 11627 11620 11497 11649 11651
+ 1 11622
= 11623 11653
refl 11621
law 11655
subst 11654 55 1 8581 11656
subst 11624 11625 11498 11652 11657
spec 9432 11497 11647
subst 11619 11621 11498 11658 11659
refl 11616
law 11661
subst 11618 11611 11498 11660 11662
+ 1 11613
= 11614 11664
refl 11612
law 11666
subst 11665 10128 51 10143 11667
subst 11615 11616 11499 11663 11668
spec 10150 11498 10151
subst 11610 11612 11499 11669 11670
refl 11561
law 11672
subst 11609 11559 11499 11671 11673
subst 11565 11566 11507 11607 11674
spec 4866 1 4867
spec 4865 11499 11676
subst 11505 11561 11507 11675 11677
subst 11505 11507 11308 11558 11678
* 447 11310
* 1789 11313
= 11681 4863
= 11313 1
* 447 447
* 1789 1789
= 11685 1
+ 447 11497
spec 10002 11497 10569
* 1 447
+ 10148 11689
* 51 1789
* 5 1789
+ 11691 11692
= 11693 1
+ 447 11689
+ 1789 11692
= 11696 10001
= 11692 1
+ 52 11293
+ 8044 539
+ 1 539
= 11700 11701
refl 11699
law 11703
subst 11702 52 1 8105 11704
spec 8112 1 8113
subst 11698 11699 11497 11705 11706
refl 11695
law 11708
subst 11697 11689 11497 11707 11709
+ 1 11692
= 11693 11711
= 11691 1
+ 10128 343
= 11714 1
+ 51 55
+ 51 343
= 11717 447
refl 11716
law 11719
subst 11718 55 1 8581 11720
+ 1 343
= 11714 11722
refl 10149
law 11724
subst 11723 10128 51 10143 11725
subst 11715 11716 447 11721 11726
spec 10150 1 10151
subst 11713 10149 447 11727 11728
refl 11690
law 11730
subst 11712 10148 447 11729 11731
subst 11694 11695 11687 11710 11732
spec 4865 447 11676
subst 11686 11690 11687 11733 11734
subst 11686 11687 11499 11688 11735
* 447 193
* 1789 6
= 11738 4863
refl 11737
law 11740
subst 11739 193 447 10591 11741
* 1 6
= 11313 11743
refl 11310
law 11745
subst 11744 193 447 10591 11746
subst 11683 11737 11684 11742 11747
subst 11683 11684 11499 11736 11748
refl 11680
law 11750
subst 11682 11310 11499 11749 11751
* 1 11313
= 11314 11753
refl 11311
law 11755
subst 11754 193 447 10591 11756
subst 11496 11680 11500 11752 11757
subst 11496 11500 11308 11679 11758
refl 11312
law 11760
subst 11495 11311 11308 11759 11761
subst 11317 11477 11318 11494 11762
subst 11317 11318 11309 11476 11763
subst 11316 11312 11309 11764 11761
+ 51 447
+ 51 11497
* 11766 11767
+ 51 1789
+ 51 11501
* 11769 11770
= 11771 1
+ 1 11506
+ 51 11773
+ 11767 11774
+ 5 11508
+ 51 11776
+ 11770 11777
= 11778 1
+ 11497 11774
+ 51 11780
+ 11501 11777
+ 51 11782
= 11783 447
= 11782 1
+ 11293 11774
+ 1 11786
+ 539 11777
+ 5 11788
= 11789 8
= 11788 1
+ 11293 11773
+ 51 11792
+ 539 11776
+ 51 11794
= 11795 447
= 11794 1
spec 11530 11506 11531
subst 11797 11524 11306 11535 11798
refl 11793
law 11800
subst 11796 11792 11306 11799 11801
spec 11366 11773 11373
subst 11791 11793 11334 11802 11803
refl 11787
law 11805
subst 11790 11786 11334 11804 11806
spec 11537 11774 11538
subst 11785 11787 11335 11807 11808
subst 11785 11335 11308 11336 11809
refl 11781
law 11811
subst 11784 11780 11308 11810 11812
+ 11770 1
+ 51 11536
= 11814 11815
spec 10003 11497 10004
spec 11816 11774 11817
subst 11779 11781 11309 11813 11818
* 51 11767
* 447 11767
+ 11820 11821
* 51 11770
* 1789 11770
+ 11823 11824
= 11825 1
+ 11767 11821
+ 11770 11824
= 11828 11814
= 11824 1
+ 1 11302
+ 11767 11831
+ 5 11319
+ 11770 11833
= 11834 1
+ 11497 11831
+ 51 11836
+ 11501 11833
+ 51 11838
= 11839 447
= 11838 1
+ 11293 11831
+ 1 11842
+ 539 11833
+ 5 11844
= 11845 8
spec 11530 11302 11531
refl 11843
law 11848
subst 11846 11842 11506 11847 11849
spec 11537 11831 11538
subst 11841 11843 11773 11850 11851
refl 11837
law 11853
subst 11840 11836 11773 11852 11854
spec 11816 11831 11817
subst 11835 11837 11774 11855 11856
* 1 11767
+ 11820 11858
* 5 11770
+ 11823 11860
= 11861 1
+ 11767 11858
+ 11770 11860
= 11864 11814
= 11860 1
+ 52 11579
+ 8044 11581
= 11868 1
+ 1 11579
+ 5 11581
= 11871 8
refl 11870
law 11873
subst 11872 11579 11302 11588 11874
+ 1 11581
= 11868 11876
refl 11867
law 11878
subst 11877 52 1 8105 11879
subst 11869 11870 11831 11875 11880
spec 8112 11497 8113
subst 11866 11867 11831 11881 11882
refl 11863
law 11884
subst 11865 11858 11831 11883 11885
+ 1 11860
= 11861 11887
= 11823 1
+ 10128 11620
+ 10128 11622
= 11891 1
+ 51 11620
+ 51 11622
= 11894 447
refl 11893
law 11896
subst 11895 11620 11497 11649 11897
= 11891 11653
refl 11890
law 11900
subst 11899 10128 51 10143 11901
subst 11892 11893 11767 11898 11902
spec 10150 11497 10151
subst 11889 11890 11767 11903 11904
refl 11859
law 11906
subst 11888 11820 11767 11905 11907
subst 11862 11863 11832 11886 11908
spec 4865 11767 11676
subst 11830 11859 11832 11909 11910
subst 11830 11832 11774 11857 11911
refl 11827
law 11913
subst 11829 11821 11774 11912 11914
+ 1 11824
= 11825 11916
refl 11822
law 11918
subst 11917 11820 11767 11905 11919
subst 11826 11827 11775 11915 11920
* 11769 1
+ 55 4863
= 11922 11923
spec 4866 447 4867
spec 11924 11767 11925
subst 11772 11822 11775 11921 11926
subst 11772 11775 11309 11819 11927
* 193 1
s 11929
* 11766 11930
* 11769 11299
= 11932 11922
= 11299 1
+ 11497 51
+ 11501 51
= 11936 1
+ 51 11293
+ 1 11938
spec 9465 11293 9467
+ 11293 51
+ 1 11941
+ 539 51
+ 5 11943
= 11944 8
= 11364 11701
spec 15 11293 1276
spec 11946 51 11947
refl 11942
law 11949
subst 11945 11941 11938 11948 11950
spec 11537 51 11538
subst 11937 11942 11939 11951 11952
subst 11937 11939 11767 11940 11953
s 11497
= 1 11936
+ 11497 0
s 11957
+ 11501 0
s 11959
= 11960 193
add0 11497
law 11962
refl 11958
law 11964
subst 11961 11957 11497 11963 11965
addS 11497 0
law 11967
subst 11937 11958 11955 11966 11968
refl 11935
law 11970
subst 11956 11935 11955 11969 11971
= 11299 193
= 11298 1
* 447 1
* 1789 5
= 11976 1
+ 55 11293
+ 343 539
= 11979 11701
refl 11978
law 11981
subst 11980 55 1 8581 11982
spec 4865 1 11676
subst 11977 11978 11497 11983 11984
= 11298 64
refl 11929
law 11987
subst 11986 193 447 10591 11988
subst 11974 11975 11497 11985 11989
refl 11930
law 11991
subst 11973 11929 11497 11990 11992
subst 11934 11955 11935 11972 11993
subst 11934 11935 11767 11954 11994
refl 11931
law 11996
subst 11933 11930 11767 11995 11997
* 1 11299
= 11300 11999
s 193
= 5621 1
+ 447 51
+ 1789 51
= 12004 1
+ 51 4703
+ 51 1792
= 12007 447
refl 12006
law 12009
subst 12008 4703 447 10574 12010
spec 10002 51 10569
subst 12005 12006 11766 12011 12012
s 447
= 1 12004
+ 447 0
s 12016
+ 1789 0
s 12018
= 12019 193
add0 447
law 12021
refl 12017
law 12023
subst 12020 12016 447 12022 12024
addS 447 0
law 12026
subst 12005 12017 12014 12025 12027
refl 12003
law 12029
subst 12015 12003 12014 12028 12030
= 5621 193
refl 12001
law 12033
subst 12032 193 447 10591 12034
subst 12002 12014 12003 12031 12035
subst 12002 12003 11766 12013 12036
* 12001 11930
refl 12038
law 12039
subst 12000 12001 11766 12037 12040
subst 11301 11931 11768 11998 12041
subst 11301 11768 11309 11928 12042
subst 11301 11309 11312 11765 12043
subst 11296 193 5 11297 12044
mp 11289 11290 12045
intro 12046
mp 11286 1276 12047
intro 12048
gen 12049
mp 196 11279 12050
intro 12051
dne 12052
intro 12053
gen 12054
mp 547 11277 12055
intro 12056
spec 198 1 1276
mp 460 2436 1276
mp 2432 12059 2443
intro 12060
mp 192 12058 12061
intro 12062
gen 12063
mp 538 12057 12064
intro 12065
imp 301 89
all 12067
+ 650 5
= 12069 17
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 325 12074
imp 12075 89
imp 12076 89
all 12077
imp 12078 89
* 193 5
spec 524 12080 1276
spec 12079 17 12081
imp 333 89
all 12083
imp 12084 89
spec 12083 1 1276
= 12069 225
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 325 12091
imp 12092 89
imp 12093 333
* 576 1
+ 12095 5
= 12096 362
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 5102 12101
imp 12102 89
imp 12103 5111
all 12104
= 294 698
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 283 12110
imp 12111 89
= 698 285
imp 12113 89
all 12114
imp 12115 89
imp 12116 89
imp 283 12117
imp 12118 89
imp 12112 12119
all 12120
all 12121
spec 529 112 1276
spec 12122 17 12123
spec 12105 5 12124
spec 12094 1 12125
mp 301 12126 1276
mp 292 12086 12127
intro 12128
mp 12085 1276 12129
intro 12130
gen 12131
mp 12068 12082 12132
intro 12133
dne 12134
gen 12135
gen 12136
gen 12137
mp 536 12066 12138
intro 12139
mp 283 1276 1276
intro 12141
intro 12142
mp 300 1276 12143
intro 12144
dne 12145
mp 283 1276 12146
mp 298 1276 1276
intro 12148
intro 12149
mp 300 1276 12150
intro 12151
dne 12152
spec 316 1 1276
= 225 1
+ 7438 17
= 12156 42
= 650 313
spec 66 279 1276
spec 12158 1 12159
refl 294
law 12161
subst 12157 293 284 12160 12162
= 1 12156
subst 12164 294 127 1276 12162
subst 12155 294 285 12163 12165
mp 286 12154 12166
intro 12167
mp 318 1276 12168
intro 12169
gen 12170
mp 297 12153 12171
intro 12172
dne 12173
mp 289 12147 12174
intro 12175
intro 12176
gen 12177
gen 12178
gen 12179
gen 12180
mp 530 12140 12181
intro 12182
= 264 168
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 263 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
imp 523 12193
all 12194
= 7 168
imp 12196 89
all 12197
imp 12198 89
+ 11280 5
= 12200 0
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12199 12205
imp 12206 89
imp 12207 89
all 12208
imp 12209 89
ind 523
+ 58 0
= 12212 0
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 451 12217
imp 12218 89
spec 12208 0 1276
mp 451 1276 10530
* 193 0
+ 12222 0
= 12223 0
spec 12214 0 1276
* 6 0
+ 12226 0
= 12227 1
mul0 193
law 12229
add0 12222
law 12231
subst 12228 12222 0 12230 12232
mp 12224 12225 12233
intro 12234
mp 12216 12221 12235
intro 12236
mp 12219 12220 12237
intro 12238
mp 12210 12211 12239
+ 234 5
= 12241 246
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 9628 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
mp 517 1276 1276
intro 12252
intro 12253
mp 519 1276 12254
intro 12255
dne 12256
+ 10718 5
= 12258 223
imp 12259 89
all 12260
imp 12261 89
imp 12262 89
imp 9715 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
= 6 246
imp 12269 89
= 1248 223
imp 12271 89
all 12272
imp 12273 89
+ 234 168
= 12275 246
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
imp 12274 12280
imp 12281 89
spec 12266 6 1276
imp 1785 89
= 1296 5
imp 12285 89
all 12286
imp 12287 89
imp 12284 12288
imp 1335 12289
spec 210 6 1276
spec 12290 246 12291
mp 6672 12292 1276
mp 12270 12293 1276
mp 12274 1276 12294
+ 251 6
= 12296 168
spec 12277 1 1276
+ 231 168
= 12299 1
s 264
+ 231 17
s 12302
= 12303 193
refl 12301
law 12305
subst 12304 264 17 1276 12306
addS 251 5
law 12308
subst 12300 12301 168 12307 12309
mp 12297 12298 12310
intro 12311
mp 12279 12295 12312
intro 12313
mp 12282 12283 12314
intro 12315
mp 12268 1276 12316
intro 12317
+ 234 0
= 12319 246
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 7562 12324
imp 12325 89
spec 12266 0 1276
spec 451 112 1276
mp 7562 1276 12328
* 246 193
+ 12330 0
= 12331 168
spec 12321 193 1276
* 223 6
+ 12334 0
= 12335 1
+ 251 246
+ 231 223
= 12338 1
+ 64 1
+ 64 168
= 12340 12341
= 1 223
= 1 168
refl 6
law 12345
subst 12344 6 246 1276 12346
refl 246
law 12348
subst 12343 246 6 12347 12349
+ 58 6
refl 12351
law 12352
subst 12342 6 246 12350 12353
subst 12339 12296 168 12310 12354
mulS 246 1
law 12356
add0 12330
law 12358
subst 12336 12330 12337 12357 12359
subst 12336 12337 168 12355 12360
mp 12332 12333 12361
intro 12362
mp 12323 12329 12363
intro 12364
mp 12326 12327 12365
intro 12366
mp 12268 1276 12367
intro 12368
mp 12270 12318 12369
intro 12370
dne 12371
mp 12268 1276 12372
intro 12373
gen 12374
mp 516 12257 12375
intro 12376
dne 12377
intro 12378
mp 263 1276 1276
intro 12380
intro 12381
mp 519 1276 12382
intro 12383
dne 12384
mp 263 12379 12385
mp 12251 1276 12386
intro 12387
gen 12388
mp 522 1276 12389
intro 12390
dne 12391
intro 12392
gen 12393
mp 12195 12240 12394
gen 12395
mp 525 12183 12396
intro 12397
= 8 246
imp 12399 89
all 12400
imp 12401 89
imp 12402 499
imp 460 12403
all 12404
imp 12405 503
imp 12406 89
imp 12407 89
imp 460 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
imp 511 12413
all 12414
= 8 0
imp 12416 89
all 12417
imp 12418 89
imp 12419 499
imp 460 12420
all 12421
imp 12422 200
imp 12423 89
imp 12424 89
imp 460 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
ind 511
= 59 168
imp 12432 89
all 12433
imp 12434 89
imp 12419 12435
imp 460 12436
all 12437
imp 102 89
imp 12438 12439
imp 12440 89
imp 12441 89
imp 451 12442
imp 12443 89
spec 12428 193 1276
= 447 0
imp 12446 89
all 12447
imp 12448 89
spec 181 0 1276
spec 1960 1 1961
spec 1959 0 12451
mp 460 12452 1276
mp 12419 12453 1276
mp 12449 12450 12454
intro 12455
dne 12456
intro 12457
intro 12458
gen 12459
mp 12438 1276 12460
mp 102 12461 7325
intro 12462
mp 12441 12221 12463
intro 12464
mp 12444 12445 12465
intro 12466
mp 12430 12431 12467
= 8 223
imp 12469 89
all 12470
imp 12471 89
imp 12472 499
imp 460 12473
all 12474
imp 740 89
imp 12475 12476
imp 12477 89
imp 12478 89
imp 460 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
* 5 168
= 447 12485
imp 12486 89
all 12487
imp 12488 89
* 17 246
= 59 12490
imp 12491 89
all 12492
imp 12493 89
imp 12402 12494
imp 460 12495
all 12496
= 113 12485
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12497 12502
imp 12503 89
imp 12504 89
imp 12489 12505
imp 12506 89
spec 12482 11743 1276
= 447 168
imp 12509 89
all 12510
imp 12511 89
spec 466 6 4139
mp 460 12513 1276
spec 451 5 1276
mp 12512 12514 12515
mp 12489 1276 12516
imp 12344 89
= 70 112
imp 12519 89
all 12520
imp 12521 89
= 70 148
imp 12523 89
all 12524
imp 12525 89
imp 12522 12526
spec 480 1 1276
spec 479 5 12528
spec 12527 168 12529
imp 563 611
imp 460 12531
spec 12532 1 1276
mp 460 12533 1276
spec 482 17 9839
spec 209 168 9837
mp 12402 12536 1276
mp 12518 12537 1276
mp 263 12535 12538
mp 495 12534 12539
mp 499 12530 12540
mp 12494 1276 12541
intro 12542
= 64 12485
spec 12492 5 1276
= 4871 12490
subst 1260 1 168 1276 1281
* 1 246
= 251 12548
spec 66 168 1276
spec 12549 5 12550
subst 12546 168 1 12547 12551
mp 12544 12545 12552
intro 12553
mp 12494 1276 12554
intro 12555
mp 12518 12543 12556
intro 12557
dne 12558
intro 12559
intro 12560
gen 12561
mp 12497 1276 12562
= 8 12485
imp 12564 89
all 12565
imp 12566 89
spec 4052 1 4053
spec 7503 11743 12568
mp 121 12569 1276
spec 490 1 1276
spec 489 6 12571
mp 12512 12572 12515
mp 12567 12570 12573
mp 12501 12563 12574
intro 12575
mp 12504 12517 12576
intro 12577
mp 12507 12508 12578
intro 12579
intro 12580
mp 121 1276 1276
intro 12582
intro 12583
mp 504 1276 12584
intro 12585
dne 12586
mp 121 12581 12587
intro 12588
mp 502 1276 1276
intro 12590
intro 12591
mp 504 1276 12592
intro 12593
dne 12594
mp 502 12589 12595
intro 12596
mp 505 1276 1276
intro 12598
intro 12599
mp 507 1276 12600
intro 12601
dne 12602
mp 505 12597 12603
intro 12604
mp 507 1276 6634
intro 12606
dne 12607
mp 460 12605 12608
intro 12609
mp 508 12610 1276
mp 12484 1276 12611
intro 12612
gen 12613
mp 510 1276 12614
intro 12615
dne 12616
intro 12617
gen 12618
mp 12415 12468 12619
gen 12620
mp 513 12398 12621
intro 12622
+ 8047 1
= 12624 69
imp 12625 89
all 12626
imp 12627 89
= 25 8047
imp 12629 89
all 12630
imp 12631 89
= 113 8854
imp 12633 89
all 12634
imp 12635 89
+ 8854 1
= 12637 5
imp 12638 89
all 12639
imp 12640 89
imp 12641 121
imp 12636 12642
spec 7504 8044 7505
spec 12643 59 12644
= 5 8044
imp 3826 121
spec 110 5 1276
spec 12647 8044 12648
= 1 8047
refl 8044
law 12651
subst 12650 8044 5 3151 12652
mp 12646 12649 12653
mp 12632 12645 12654
= 12637 148
imp 12656 89
all 12657
imp 12658 89
imp 460 12659
imp 9650 12660
= 147 1863
imp 12662 89
all 12663
imp 12664 89
imp 108 12665
imp 7554 12666
all 12667
= 2332 112
imp 12669 89
all 12670
imp 12671 89
= 1828 148
imp 12673 89
all 12674
imp 12675 89
imp 108 12676
imp 12672 12677
all 12678
all 12679
spec 157 5 1276
spec 12680 5 12681
spec 12668 51 12682
spec 12661 1 12683
mp 1870 12684 1972
mp 460 12685 1276
mp 12628 12655 12686
intro 12687
gen 12688
gen 12689
mp 491 12623 12690
intro 12691
+ 1796 1
= 12693 1792
imp 12694 89
all 12695
imp 12696 89
= 3537 18
imp 12698 89
all 12699
imp 12700 89
imp 12701 7501
all 12702
spec 166 5 1276
spec 12703 1 12704
spec 164 51 12705
= 169 1792
imp 12707 89
all 12708
imp 12709 89
= 12693 168
imp 12711 89
all 12712
imp 12713 89
+ 3488 1
= 12715 246
imp 12716 89
all 12717
imp 12718 89
= 12715 5
imp 12720 89
all 12721
imp 12722 89
imp 1335 12723
imp 12719 12724
+ 3524 1
= 12726 17
imp 12727 89
all 12728
imp 12729 89
= 12726 5
imp 12731 89
all 12732
imp 12733 89
imp 108 12734
imp 12730 12735
all 12736
spec 125 1792 1276
spec 12737 6 12738
spec 12725 4703 12739
= 1792 6
imp 1798 12723
spec 110 1792 1276
spec 12742 6 12743
subst 12344 6 1789 1823 12346
subst 1798 1789 6 12745 1795
mp 12741 12744 12746
mp 12714 12740 12747
= 7 1792
imp 12749 89
all 12750
imp 12751 89
= 386 168
imp 12753 89
all 12754
imp 12755 89
imp 186 1335
imp 12756 12757
spec 1753 193 1755
spec 12758 4703 12759
mp 173 12760 1276
= 193 4703
imp 10572 186
spec 110 193 1276
spec 12763 4703 12764
subst 10575 4703 447 10574 10589
subst 10572 447 4703 12766 10591
mp 12762 12765 12767
mp 12752 12761 12768
mp 12710 12748 12769
mp 12697 12706 12770
intro 12771
gen 12772
gen 12773
mp 484 12692 12774
intro 12775
= 2479 548
imp 12777 89
all 12778
imp 12779 89
* 112 64
= 12781 69
spec 12778 64 1276
* 127 8673
= 12784 1
* 469 5
* 1863 17
= 12787 4871
refl 12786
law 12789
subst 12788 469 17 1276 12790
= 1 12787
spec 3400 5 3407
subst 12792 12786 12781 12793 12790
subst 12785 12786 69 12791 12794
mp 12782 12783 12795
intro 12796
mp 12780 1276 12797
intro 12798
gen 12799
mp 472 1276 12800
intro 12801
dne 12802
intro 12803
gen 12804
gen 12805
gen 12806
mp 481 12776 12807
intro 12808
+ 10128 1
= 12810 69
imp 12811 89
all 12812
imp 12813 89
= 447 10128
imp 12815 89
all 12816
imp 12817 89
= 12810 5
imp 12819 89
all 12820
imp 12821 89
imp 12822 460
imp 12818 12823
spec 1960 10128 1961
spec 12824 59 12825
= 51 10128
= 51 1
imp 12828 460
spec 110 51 1276
spec 12829 10128 12830
= 1 10128
refl 10128
law 12833
subst 12832 10128 51 10143 12834
mp 12827 12831 12835
mp 12818 12826 12836
= 12810 148
imp 12838 89
all 12839
imp 12840 89
imp 460 12841
imp 673 12842
= 7573 1863
imp 12844 89
all 12845
imp 12846 89
imp 108 12847
imp 559 12848
all 12849
spec 7588 5 7589
spec 12850 51 12851
spec 12843 1 12852
mp 456 12853 1276
mp 460 12854 1276
mp 12814 12837 12855
intro 12856
intro 12857
gen 12858
gen 12859
mp 468 12809 12860
intro 12861
imp 97 451
spec 175 0 1276
spec 12863 1 12864
mp 97 12865 4067
gen 12866
mp 452 12862 12867
intro 12868
= 51 350
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
imp 348 12874
imp 12875 89
= 51 285
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 283 12881
imp 12882 89
s 1754
+ 12884 1
= 12885 368
imp 12886 89
all 12887
imp 12888 89
+ 373 1754
= 51 12890
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
imp 12889 12895
imp 12896 89
imp 12883 12897
imp 361 12898
all 12899
all 12900
imp 12876 89
imp 12901 12902
imp 12903 89
imp 12904 89
imp 12876 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
spec 443 51 1276
s 10128
= 342 12912
imp 12913 89
all 12914
imp 12915 89
* 1 12912
+ 12917 51
= 51 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12916 12923
imp 12924 89
* 168 51
s 12926
= 7 12927
imp 12928 89
all 12929
imp 12930 89
* 1 12927
+ 12932 5
= 51 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 12931 12938
imp 12939 89
+ 4711 1
* 366 51
s 12942
= 12941 12943
imp 12944 89
all 12945
imp 12946 89
* 1 12943
+ 12948 4692
= 51 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12947 12954
imp 12955 89
imp 12940 12956
imp 361 12957
all 12958
all 12959
imp 12925 89
imp 12960 12961
imp 12962 89
imp 12963 89
imp 12925 12964
imp 12965 89
spec 12908 51 1276
+ 341 0
= 12968 12912
spec 12914 0 1276
= 12968 1
+ 51 51
= 1 12912
= 12912 1
= 1 12972
= 12972 1
+ 51 0
s 12977
= 12978 193
add0 51
law 12980
refl 12978
law 12982
subst 12979 12977 51 12981 12983
addS 51 0
law 12985
subst 12976 12978 341 12984 12986
refl 12972
law 12988
subst 12975 12972 341 12987 12989
= 12912 193
refl 12912
law 12992
subst 12991 10128 51 10143 12993
subst 12974 341 12972 12990 12994
subst 12973 12912 12972 12995 12993
+ 12972 0
add0 12972
law 12998
= 12968 10577
refl 12968
law 13001
subst 13000 341 12972 12990 13002
subst 12971 12997 12972 12999 13003
subst 12971 12972 12912 12996 13004
mp 12969 12970 13005
intro 13006
mp 12916 1276 13007
* 0 12912
+ 13009 51
= 51 13010
spec 12920 0 1276
= 1 13010
= 13010 1
+ 0 51
spec 3 51 1276
= 13010 4703
= 13009 1
* 0 12972
spec 49 12972 1276
= 13009 48
refl 13009
law 13022
subst 13021 12912 12972 12995 13023
subst 13018 13019 0 13020 13024
refl 13010
law 13026
subst 13017 13009 0 13025 13027
subst 13014 13015 51 13016 13028
subst 13013 13010 51 13029 13027
mp 13011 13012 13030
intro 13031
mp 12922 13008 13032
intro 13033
mp 12925 1276 13034
mp 12960 1276 6728
mp 12925 13036 13034
intro 13037
mp 12963 13035 13038
intro 13039
mp 12966 12967 13040
intro 13041
mp 12910 12911 13042
intro 13043
gen 13044
mp 446 12869 13045
intro 13046
= 5 51
= 17 51
= 224 1759
imp 13050 89
all 13051
imp 13052 89
+ 4266 127
= 112 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13053 13059
imp 13060 89
= 112 1
imp 5298 13062
imp 13061 13063
= 169 1770
imp 13065 89
all 13066
imp 13067 89
+ 5257 17
= 127 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13068 13074
imp 13075 89
= 7 1770
imp 13077 89
all 13078
imp 13079 89
+ 5257 5
= 127 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13080 13086
imp 13087 89
imp 13088 104
imp 13076 13089
all 13090
= 362 314
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 312 13096
imp 13097 89
= 362 326
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 325 13103
imp 13104 89
imp 13105 104
imp 13098 13106
all 13107
all 13108
all 13109
spec 339 5 1276
spec 13110 1 13111
spec 337 0 13112
spec 13091 17 13113
spec 13064 51 13114
mp 398 13115 1276
mp 357 13116 1276
intro 13117
mp 398 1276 1276
intro 13119
intro 13120
mp 400 1276 13121
intro 13122
dne 13123
mp 398 13118 13124
intro 13125
mp 385 1276 1276
intro 13127
intro 13128
mp 400 1276 13129
intro 13130
dne 13131
mp 385 13126 13132
intro 13133
mp 401 1276 1276
intro 13135
intro 13136
mp 403 1276 13137
intro 13138
dne 13139
mp 401 13134 13140
intro 13141
mp 403 1276 4596
intro 13143
dne 13144
mp 357 13142 13145
intro 13146
mp 404 13147 1276
mp 13049 1276 13148
intro 13149
gen 13150
mp 406 1276 13151
intro 13152
dne 13153
mp 13048 1276 13154
intro 13155
gen 13156
mp 409 1276 13157
intro 13158
dne 13159
intro 13160
gen 13161
gen 13162
mp 414 13047 13163
intro 13164
+ 650 17
= 13166 225
imp 13167 89
all 13168
imp 13169 89
imp 13170 89
imp 312 13171
imp 13172 89
+ 7615 112
= 13174 362
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 7419 13179
imp 13180 89
= 7 6772
imp 13182 89
all 13183
imp 13184 89
+ 7615 5
= 13186 362
imp 13187 89
all 13188
imp 13189 89
imp 13190 89
imp 13185 13191
imp 13192 89
imp 13193 3826
imp 13181 13194
+ 7627 17
= 13196 698
imp 13197 89
all 13198
imp 13199 89
imp 13200 89
imp 6807 13201
imp 13202 89
= 7 6803
imp 13204 89
all 13205
imp 13206 89
+ 7627 5
= 13208 698
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13207 13213
imp 13214 89
imp 13215 104
imp 13203 13216
all 13217
= 252 794
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 250 13223
imp 13224 89
= 264 794
imp 13226 89
all 13227
imp 13228 89
imp 13229 89
imp 263 13230
imp 13231 89
imp 13232 104
imp 13225 13233
all 13234
all 13235
spec 276 127 1276
spec 13236 278 13237
spec 13218 5 13238
spec 13195 1 13239
+ 6777 5
= 362 13241
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 13185 13246
imp 13247 89
imp 13248 13193
+ 7649 5
= 13250 698
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 697 13255
imp 13256 89
imp 707 13257
all 13258
= 794 285
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 283 13264
imp 13265 89
= 294 794
imp 13267 89
all 13268
imp 13269 89
imp 13270 89
imp 283 13271
imp 13272 89
imp 13266 13273
all 13274
all 13275
spec 305 127 1276
spec 13276 112 13277
spec 13259 17 13278
spec 13249 5 13279
mp 321 13280 1276
mp 13173 13240 13281
spec 13249 1 13279
mp 333 13283 1276
mp 12093 13282 13284
intro 13285
intro 13286
gen 13287
gen 13288
gen 13289
gen 13290
gen 13291
mp 340 13165 13292
intro 13293
mp 291 1276 12143
intro 13295
dne 13296
mp 283 1276 13297
spec 13168 1 1276
= 12156 1
subst 13300 285 127 7358 12163
mp 295 13299 13301
intro 13302
mp 13170 1276 13303
intro 13304
gen 13305
mp 288 7348 13306
intro 13307
dne 13308
mp 298 13298 13309
intro 13310
intro 13311
gen 13312
gen 13313
gen 13314
gen 13315
mp 306 13294 13316
intro 13317
imp 236 89
all 13319
= 232 12302
= 4874 3484
= 127 112
imp 13322 13323
= 3464 13
= 225 5
imp 13325 13326
all 13327
spec 46 112 1276
spec 13328 17 13329
spec 13324 231 13330
+ 4176 127
= 13332 1
= 362 1
+ 10718 112
+ 4176 112
= 13335 13336
imp 495 3826
imp 121 13338
spec 214 5 1276
spec 13339 1 13340
= 386 226
imp 13342 89
all 13343
imp 13344 89
= 224 893
imp 13346 89
all 13347
imp 13348 89
+ 1005 112
= 13350 362
+ 10718 127
= 13352 362
imp 13353 204
imp 13351 13354
imp 13349 13355
= 1467 1376
imp 13357 89
all 13358
imp 13359 89
+ 1171 127
= 13361 698
* 893 1
+ 13363 225
= 13364 698
imp 13365 204
imp 13362 13366
imp 13360 13367
all 13368
= 1568 1423
imp 13370 89
all 13371
imp 13372 89
+ 1496 225
= 13374 794
* 1376 1
+ 13376 17
= 13377 794
imp 13378 204
imp 13375 13379
imp 13373 13380
all 13381
all 13382
= 224 1523
imp 13384 89
all 13385
imp 13386 89
+ 1597 112
= 13388 827
* 1423 1
+ 13390 17
= 13391 827
imp 13392 204
imp 13389 13393
imp 13387 13394
all 13395
all 13396
all 13397
= 232 1476
= 235 1476
imp 13400 204
imp 13399 13401
imp 230 13402
all 13403
all 13404
all 13405
all 13406
spec 244 225 1276
spec 13407 127 13408
spec 13398 17 13409
spec 13383 112 13410
spec 13369 1 13411
spec 13356 5 13412
mp 13345 13413 1276
mp 236 13414 1276
mp 233 13415 1276
mp 108 13341 13416
= 1467 893
imp 13418 89
all 13419
imp 13420 89
= 13332 362
= 13335 362
imp 13423 495
imp 13422 13424
imp 13421 13425
= 1568 1376
imp 13427 89
all 13428
imp 13429 89
+ 1171 225
= 13431 698
+ 13363 127
= 13433 698
imp 13434 204
imp 13432 13435
imp 13430 13436
all 13437
= 2136 1423
imp 13439 89
all 13440
imp 13441 89
+ 1496 362
= 13443 794
imp 13444 13379
imp 13442 13445
all 13446
all 13447
spec 13398 112 13409
spec 13448 17 13449
spec 13438 5 13450
spec 13426 1 13451
mp 230 13452 1276
mp 233 13453 1276
mp 236 13454 1276
mp 204 13417 13455
subst 3372 5 1 13456 3374
subst 1260 1 5 13457 1281
refl 12302
law 13459
subst 13337 5 1 13458 13460
= 1 13350
refl 235
law 13463
subst 13462 235 225 1276 13464
subst 13334 235 12302 13461 13465
subst 13333 225 12302 13466 1276
mp 13321 13331 13467
mp 3927 1276 13468
intro 13469
gen 13470
mp 13320 1276 13471
intro 13472
dne 13473
mp 37 1276 13474
intro 13475
gen 13476
mp 255 1276 13477
intro 13478
dne 13479
intro 13480
mp 268 1276 1276
intro 13482
intro 13483
mp 270 1276 13484
intro 13485
dne 13486
mp 268 13481 13487
intro 13488
mp 270 1276 12382
intro 13490
dne 13491
mp 263 13489 13492
intro 13493
mp 271 13494 1276
intro 13495
mp 256 1276 1276
intro 13497
intro 13498
mp 258 1276 13499
intro 13500
dne 13501
mp 256 13496 13502
intro 13503
mp 250 1276 1276
intro 13505
intro 13506
mp 258 1276 13507
intro 13508
dne 13509
mp 250 13504 13510
intro 13511
mp 259 13512 1276
intro 13513
intro 13514
gen 13515
gen 13516
gen 13517
gen 13518
mp 277 13318 13519
intro 13520
s 13332
+ 13522 1
= 13523 13332
imp 13524 89
all 13525
imp 13526 89
spec 181 232 1276
+ 13350 1
= 13529 13332
imp 13530 89
all 13531
imp 13532 89
= 13523 13350
imp 13534 89
all 13535
imp 13536 89
+ 4522 225
s 13538
+ 13539 1
+ 4918 127
= 13540 13541
imp 13542 89
all 13543
imp 13544 89
+ 13541 1
= 13546 5
imp 13547 89
all 13548
imp 13549 89
= 13540 5
imp 13551 89
all 13552
imp 13553 89
imp 13550 13554
imp 13545 13555
* 1376 127
+ 13557 362
s 13558
+ 13559 1
= 13560 17
imp 13561 89
all 13562
imp 13563 89
= 13560 5
imp 13565 89
all 13566
imp 13567 89
imp 108 13568
imp 13564 13569
all 13570
s 232
spec 125 13572 1276
spec 13571 235 13573
spec 13556 232 13574
+ 4176 226
+ 13576 1
= 13577 13350
imp 13578 89
all 13579
imp 13580 89
= 13523 13576
imp 13582 89
all 13583
imp 13584 89
+ 4522 893
= 13540 13586
imp 13587 89
all 13588
imp 13589 89
+ 13586 1
= 13591 5
imp 13592 89
all 13593
imp 13594 89
imp 13595 13554
imp 13590 13596
spec 13571 12338 13573
spec 13597 235 13598
+ 4176 223
+ 13600 1
= 13601 13576
imp 13602 89
all 13603
imp 13604 89
= 13523 13600
imp 13606 89
all 13607
imp 13608 89
+ 4522 226
= 13540 13610
imp 13611 89
all 13612
imp 13613 89
+ 13610 1
= 13615 5
imp 13616 89
all 13617
imp 13618 89
imp 13619 13554
imp 13614 13620
+ 231 246
spec 13571 13622 13573
spec 13621 12338 13623
= 13572 13622
= 13522 1
imp 13626 13554
spec 110 13572 1276
spec 13627 13622 13628
= 1 13600
addS 231 112
law 13631
refl 13622
law 13633
subst 13630 13622 13572 13632 13634
mp 13625 13629 13635
mp 13609 13624 13636
+ 4176 1
= 13638 4176
imp 13639 89
all 13640
imp 13641 89
+ 4522 1
= 13643 4522
imp 13644 89
all 13645
imp 13646 89
= 1467 5
imp 13648 89
all 13649
imp 13650 89
+ 4522 5
= 13615 13652
imp 13653 89
all 13654
imp 13655 89
imp 13651 13656
imp 13647 13657
+ 13557 1
= 13659 13557
imp 13660 89
all 13661
imp 13662 89
+ 13557 17
+ 13664 1
+ 13557 5
= 13665 13666
imp 13667 89
all 13668
imp 13669 89
imp 108 13670
imp 13663 13671
all 13672
+ 5781 1
= 13674 112
imp 13675 89
all 13676
imp 13677 89
+ 5781 17
+ 13679 1
= 13680 135
imp 13681 89
all 13682
imp 13683 89
imp 108 13684
imp 13678 13685
all 13686
all 13687
spec 144 231 1276
spec 13688 231 13689
spec 13673 246 13690
spec 13658 223 13691
spec 92 231 1276
mp 13642 13692 13693
mp 230 13694 1276
mp 13605 13637 13695
mp 13585 13599 13696
+ 1005 1
= 13698 13350
imp 13699 89
all 13700
imp 13701 89
= 13577 1005
imp 13703 89
all 13704
imp 13705 89
= 13591 4918
imp 13707 89
all 13708
imp 13709 89
= 4919 5
imp 13711 89
all 13712
imp 13713 89
imp 13714 13595
imp 13710 13715
+ 13557 1376
+ 13717 1
= 13718 17
imp 13719 89
all 13720
imp 13721 89
= 13718 5
imp 13723 89
all 13724
imp 13725 89
imp 108 13726
imp 13722 13727
all 13728
spec 125 12338 1276
spec 13729 234 13730
spec 13716 235 13731
* 226 168
+ 13733 1
= 13734 1005
imp 13735 89
all 13736
imp 13737 89
= 13577 13733
imp 13739 89
all 13740
imp 13741 89
* 893 246
= 13591 13743
imp 13744 89
all 13745
imp 13746 89
+ 13743 1
= 13748 5
imp 13749 89
all 13750
imp 13751 89
imp 13752 13595
imp 13747 13753
spec 13729 12334 13730
spec 13754 234 13755
= 12338 12334
= 13576 1
imp 13758 13595
spec 110 12338 1276
spec 13759 12334 13760
= 1 13733
mulS 223 5
law 13763
refl 12334
law 13765
subst 13762 12334 12338 13764 13766
mp 13757 13761 13767
mp 13742 13756 13768
= 13748 1171
imp 13770 89
all 13771
imp 13772 89
imp 1335 13773
imp 4521 13774
= 2136 1376
imp 13776 89
all 13777
imp 13778 89
= 4928 1496
imp 13780 89
all 13781
imp 13782 89
imp 108 13783
imp 13779 13784
all 13785
= 5680 112
imp 13787 89
all 13788
imp 13789 89
* 1423 17
+ 13791 1
= 13792 148
imp 13793 89
all 13794
imp 13795 89
imp 108 13796
imp 13790 13797
all 13798
all 13799
spec 157 223 1276
spec 13800 223 13801
spec 13786 6 13802
spec 13775 1 13803
mp 1471 13804 4555
mp 186 13805 1276
mp 13738 13769 13806
mp 13706 13732 13807
= 235 235
spec 13700 17 1276
mp 13809 13810 13464
intro 13811
mp 13702 13808 13812
mp 13581 13697 13813
mp 13537 13575 13814
= 235 232
= 13350 1
imp 13817 13550
spec 110 235 1276
spec 13818 232 13819
= 1 13332
refl 232
law 13822
subst 13821 232 225 1276 13823
subst 13817 225 232 13824 1276
mp 13816 13820 13825
mp 13533 13815 13826
mp 13527 13528 13827
intro 13828
imp 204 89
spec 221 1 1276
spec 220 5 13831
mp 13830 13832 1276
mp 186 13829 13833
intro 13834
dne 13835
intro 13836
intro 13837
intro 13838
gen 13839
gen 13840
gen 13841
gen 13842
gen 13843
gen 13844
mp 245 13521 13845
intro 13846
imp 1260 89
spec 209 5 9837
imp 503 495
spec 206 5 1276
spec 13850 1 13851
mp 200 13852 1276
mp 204 13849 13853
spec 12647 1 12648
subst 1260 1 5 1276 1281
mp 104 13855 13856
mp 108 1276 13857
intro 13858
mp 13848 13854 13859
intro 13860
gen 13861
gen 13862
mp 222 13847 13863
intro 13864
spec 1753 1 1755
spec 9605 5 13866
spec 5602 1 5603
mp 108 13868 1276
mp 187 13869 1276
mp 186 13867 13870
mp 204 13871 1276
mp 6709 6710 13872
intro 13873
dne 13874
intro 13875
intro 13876
gen 13877
gen 13878
mp 215 13865 13879
intro 13880
mp 192 12058 1276
spec 942 1 1276
+ 223 5
= 13884 1
= 1 133
refl 135
law 13887
subst 13886 135 17 1276 13888
subst 3931 17 135 13889 3939
= 13884 128
+ 51 3484
+ 112 193
+ 127 6
= 1 13894
= 13894 1
+ 127 1789
= 13897 1
+ 51 3536
= 13899 447
spec 4875 1 4876
refl 3515
law 13902
subst 13900 113 3484 13901 13903
+ 127 447
+ 51 128
= 13905 13906
spec 8440 51 8441
spec 13907 1 13908
subst 13898 3515 13892 13904 13909
= 13894 128
refl 13893
law 13912
subst 13911 193 447 10591 13913
subst 13896 3514 13892 13910 13914
subst 13895 13893 13892 13915 13913
+ 3458 1
+ 3512 5
= 13918 1
+ 3512 1
= 13920 13906
spec 10003 112 10004
spec 13921 1 13922
subst 13919 3515 13892 13904 13923
= 13884 13
refl 386
law 13926
subst 13925 246 3458 4894 13927
subst 13885 13917 13892 13924 13928
subst 13885 13892 13893 13916 13929
subst 13891 193 5 11297 13930
subst 13885 135 17 13890 13931
mp 9600 13883 13932
intro 13933
mp 944 1276 13934
intro 13935
gen 13936
mp 196 13882 13937
intro 13938
dne 13939
mp 9603 1276 13940
intro 13941
= 112 113
subst 13943 0 1 2443 3189
subst 13062 25 5 1276 13944
mp 37 1276 13945
intro 13946
dne 13947
mp 9603 1276 13948
intro 13949
mp 192 13942 13950
intro 13951
dne 13952
mp 9603 1276 13953
intro 13954
gen 13955
mp 107 1276 13956
intro 13957
dne 13958
intro 13959
intro 13960
gen 13961
gen 13962
mp 211 13881 13963
intro 13964
imp 186 89
= 8 168
imp 13967 89
all 13968
imp 13969 89
imp 13966 13970
all 13971
imp 206 13972
all 13973
imp 97 89
imp 13975 12419
all 13976
ind 206
mp 97 1276 4067
intro 13979
dne 13980
intro 13981
gen 13982
mp 13977 13978 13983
= 25 246
imp 13985 89
all 13986
imp 13987 89
spec 175 1 1276
spec 174 17 13989
imp 12476 563
spec 13991 1 1276
= 224 6
imp 13993 89
all 13994
imp 13995 89
imp 740 13996
spec 175 17 1276
spec 13997 1 13998
mp 121 13999 1276
subst 1339 193 5 11297 14000
mp 9603 1276 14001
intro 14002
mp 503 13992 14003
mp 495 13990 14004
subst 12472 193 5 11297 14005
mp 13988 1276 14006
intro 14007
gen 14008
mp 196 13882 14009
intro 14010
dne 14011
mp 13970 1276 14012
intro 14013
spec 97 6 1276
subst 12402 0 1 2443 14015
mp 13970 1276 14016
intro 14017
mp 192 14014 14018
intro 14019
dne 14020
intro 14021
gen 14022
intro 14023
gen 14024
mp 13974 13984 14025
mp 207 13965 14026
intro 14027
= 193 0
imp 14029 89
= 6 193
imp 14031 89
all 14032
imp 14033 89
imp 14030 14034
imp 198 14035
all 14036
= 0 0
imp 14038 89
= 0 193
imp 14040 89
all 14041
imp 14042 89
imp 14039 14043
ind 198
mp 14038 1276 4070
intro 14046
dne 14047
intro 14048
mp 14044 14045 14049
= 193 193
spec 14032 1 1276
refl 193
law 14053
mp 14051 14052 14054
intro 14055
intro 14056
intro 14057
gen 14058
mp 14037 14050 14059
mp 199 14028 14060
intro 14061
mp 186 13867 1276
spec 110 1 1276
spec 109 5 14064
subst 3372 5 1 1276 3374
mp 1260 14065 14066
mp 204 14063 14067
mp 6709 6710 14068
intro 14069
intro 14070
gen 14071
gen 14072
mp 190 14062 14073
intro 14074
nz 1
law 14076
+ 5 193
= 14078 1799
+ 1 6
= 14080 10577
= 6 0
imp 14081 14082
+ 1 168
= 14084 13
= 168 5
imp 14085 14086
all 14087
spec 46 193 1276
spec 14088 0 14089
spec 14083 5 14090
+ 17 6
= 14092 1
= 1 1801
refl 1799
law 14095
subst 14094 1799 5 1805 14096
subst 10548 5 1799 14097 1276
+ 17 1789
= 14099 1
+ 17 447
= 14101 10557
spec 8284 51 8285
spec 14102 1 14103
subst 14100 9464 10545 10555 14104
= 14092 25
refl 14078
law 14107
subst 14106 193 447 10591 14108
subst 14093 9463 10545 14105 14109
subst 14093 10545 7 10567 14110
subst 14093 7 1799 14098 14111
mp 14079 14091 14112
mp 14029 14077 14113
mp 89 1276 14114
intro 14115
gen 14116
mp 179 1276 14117
intro 14118
dne 14119
intro 14120
gen 14121
mp 182 14075 14122
intro 14123
spec 12754 1 1276
+ 246 5
= 14126 193
= 1 135
refl 25
law 14129
subst 14128 25 5 1276 14130
subst 3372 5 25 14131 3374
= 14126 1
+ 51 42
s 25
s 135
= 1 14136
= 14136 1
+ 42 51
+ 5 112
+ 14140 51
= 14141 1
+ 1 3456
spec 9465 17 9467
+ 1 1796
+ 5 3488
= 14146 8
refl 14145
law 14148
subst 14147 1796 3456 3487 14149
+ 14140 1
= 14151 8282
spec 22 17 7993
spec 14152 51 14153
subst 14142 14145 14143 14150 14154
subst 14142 14143 14134 14144 14155
s 42
= 1 14141
+ 42 0
s 14159
+ 14140 0
s 14161
= 14162 193
add0 42
law 14164
refl 14160
law 14166
subst 14163 14159 42 14165 14167
addS 42 0
law 14169
subst 14142 14160 14157 14168 14170
refl 14139
law 14172
subst 14158 14139 14157 14171 14173
= 14136 193
spec 3485 1 3486
refl 14135
law 14177
subst 14175 25 42 14176 14178
subst 14138 14157 14139 14174 14179
subst 14138 14139 14134 14156 14180
subst 14137 14135 14134 14181 14178
+ 3458 5
= 14183 1
+ 51 135
= 14185 447
refl 10557
law 14187
subst 14186 25 42 14176 14188
= 13917 3515
spec 10003 17 10004
spec 14190 1 14191
subst 14184 10557 14134 14189 14192
= 14126 13
refl 169
law 14195
subst 14194 168 3456 3502 14196
subst 14133 10556 14134 14193 14197
subst 14133 14134 14135 14182 14198
subst 14127 25 5 14132 14199
mp 170 14125 14200
intro 14201
mp 12756 1276 14202
intro 14203
gen 14204
mp 107 1276 14205
intro 14206
dne 14207
intro 14208
gen 14209
gen 14210
mp 176 14124 14211
intro 14212
spec 130 1 1276
+ 113 5
= 14215 18
= 3537 113
= 3536 112
imp 14217 14218
= 6158 8
= 6157 5
imp 14220 14221
all 14222
spec 40 113 1276
spec 14223 17 14224
spec 14219 5 14225
+ 3536 17
= 14227 1
+ 1 14140
+ 133 5
= 1 14230
= 14230 1
+ 3451 5
= 14233 1
+ 5 3484
spec 32 112 8300
+ 17 3536
= 14237 25
refl 8282
law 14239
subst 14238 113 3484 13901 14240
+ 3451 1
+ 17 128
= 14242 14243
spec 7950 112 7951
spec 14244 1 14245
subst 14234 8282 14235 14241 14246
subst 14234 14235 14229 14236 14247
= 14230 13
spec 4875 5 4876
refl 159
law 14251
subst 14249 135 14140 14250 14252
subst 14232 14151 14229 14248 14253
subst 14231 159 14229 14254 14252
+ 3484 5
+ 5 127
+ 14257 17
= 14258 1
+ 1 135
+ 5 133
= 14261 8
refl 14260
law 14263
subst 14262 135 14140 14250 14264
+ 14257 1
= 14266 3518
spec 22 112 7993
spec 14267 5 14268
subst 14259 14260 14229 14265 14269
= 14227 42
refl 14215
law 14272
subst 14271 113 3484 13901 14273
subst 14228 14256 14229 14270 14274
subst 14228 14229 159 14255 14275
subst 14228 159 18 1276 14276
mp 14216 14226 14277
mp 114 14214 14278
intro 14279
mp 132 1276 14280
intro 14281
gen 14282
mp 162 1276 14283
intro 14284
dne 14285
intro 14286
gen 14287
gen 14288
gen 14289
mp 167 14213 14290
intro 14291
= 4783 146
imp 14293 89
all 14294
imp 14295 89
= 4795 1125
imp 14297 89
all 14298
imp 14299 89
+ 4692 2479
+ 1125 14301
= 14302 146
spec 14298 14301 1276
+ 4697 64
+ 3298 14305
= 14306 1032
= 1 7837
refl 655
law 14309
subst 14308 655 127 1276 14310
subst 7355 127 655 14311 7357
* 7837 5
+ 4697 14313
+ 3298 14314
* 7837 1
= 14315 14316
= 1 3536
refl 113
law 14319
subst 14318 113 17 1276 14320
subst 3931 17 113 14321 3939
= 14315 1
+ 4692 901
+ 1981 14324
+ 64 14325
* 655 113
* 7837 3536
= 1 14328
= 14328 1
+ 5 225
* 14331 3484
+ 17 362
* 14333 14257
= 14334 1
+ 64 4692
+ 1981 901
+ 14336 14337
+ 8673 4697
+ 363 5045
+ 14339 14340
= 14341 1
+ 4692 14337
+ 64 14343
+ 4697 14340
+ 8673 14345
= 14346 8691
+ 4697 7920
+ 363 4698
= 14348 14349
spec 10994 1981 10995
spec 14350 901 14351
refl 14344
law 14353
subst 14347 14343 14325 14352 14354
+ 14339 1
+ 8673 4698
= 14356 14357
spec 8801 4692 8802
spec 14358 14337 14359
subst 14342 14344 14326 14355 14360
* 5 3484
* 225 3484
+ 14362 14363
* 17 14257
* 362 14257
+ 14365 14366
= 14367 1
+ 14336 14363
+ 14339 14366
= 14370 14356
= 14366 1
+ 1980 1125
+ 1871 3298
= 14374 1
+ 1981 1125
+ 363 3298
= 14377 7920
spec 8511 112 8512
refl 14376
law 14380
subst 14378 1125 901 14379 14381
+ 1 3298
= 14374 14383
refl 14373
law 14385
subst 14384 1980 1981 8513 14386
subst 14375 14376 14337 14382 14387
* 362 8
+ 1871 8510
= 14389 14390
* 698 8
+ 1879 11112
= 14392 14393
all 14394
spec 74 225 1276
spec 14395 1 14396
spec 14391 112 14397
subst 14372 14373 14337 14388 14398
refl 14369
law 14400
subst 14371 14363 14337 14399 14401
+ 1 14366
= 14367 14403
= 14365 1
+ 59 4692
+ 69 4697
= 14407 4699
refl 14406
law 14409
subst 14408 59 64 10048 14410
spec 8061 1 8062
spec 72 112 14412
subst 14405 14406 14336 14411 14413
refl 14364
law 14415
subst 14404 14362 14336 14414 14416
subst 14368 14369 14338 14402 14417
* 14333 1
+ 70 8510
= 14419 14420
* 135 1
+ 469 59
= 14422 14423
all 14424
spec 80 5 1276
spec 14425 225 14426
spec 14421 3484 14427
subst 14335 14364 14338 14418 14428
subst 14335 14338 14326 14361 14429
* 14331 113
* 14333 3536
= 14432 14419
refl 14431
law 14434
subst 14433 113 3484 13901 14435
* 1 3536
= 14328 14437
spec 8153 5 8154
refl 14327
law 14440
subst 14438 655 14331 14439 14441
subst 14330 14431 14332 14436 14442
subst 14330 14332 14326 14430 14443
subst 14329 14327 14326 14444 14441
+ 1981 4692
+ 64 14446
+ 901 14447
+ 363 4697
+ 8673 14449
+ 5045 14450
= 14451 1
+ 901 14446
+ 64 14453
+ 5045 14449
+ 8673 14455
= 14456 8691
= 14455 1
+ 901 4692
+ 1981 14459
+ 5045 4697
+ 363 14461
= 14462 7920
+ 5045 1
+ 1 5045
= 14464 14465
spec 15 901 1276
spec 14466 4692 14467
refl 14460
law 14469
subst 14463 14459 14324 14468 14470
+ 5045 7920
+ 363 14464
= 14472 14473
+ 5072 8
+ 5072 1
+ 5 14476
= 14475 14477
all 14478
spec 34 901 1276
spec 14479 1981 14480
spec 14474 4692 14481
subst 14458 14460 14325 14471 14482
refl 14454
law 14484
subst 14457 14453 14325 14483 14485
+ 5045 8691
+ 8673 14464
= 14487 14488
spec 14479 64 14480
spec 14489 14446 14490
subst 14452 14454 14326 14486 14491
* 655 1
+ 4692 14493
+ 901 14494
+ 5045 14314
= 14496 14464
= 14314 1
+ 64 1981
+ 4692 14499
+ 8673 363
+ 4697 14501
= 14502 1
+ 4692 1981
+ 64 14504
+ 4697 363
+ 8673 14506
= 14507 8691
spec 4700 1981 4701
refl 14505
law 14510
subst 14508 14504 14446 14509 14511
+ 4697 8691
= 14513 14357
spec 10994 64 10995
spec 14514 1981 14515
subst 14503 14505 14447 14512 14516
= 14314 4698
= 14313 1
* 14331 1
* 14333 5
= 14521 1
+ 59 1980
+ 69 1871
= 14524 1
+ 64 1980
+ 8673 1871
= 14527 8691
refl 14526
law 14529
subst 14528 1980 1981 8513 14530
= 14524 8517
refl 14523
law 14533
subst 14532 59 64 10048 14534
subst 14525 14526 14499 14531 14535
spec 14421 1 14427
subst 14522 14523 14499 14536 14537
= 14313 64
refl 14493
law 14540
subst 14539 655 14331 14439 14541
subst 14519 14520 14499 14538 14542
refl 14494
law 14544
subst 14518 14493 14499 14543 14545
subst 14498 14500 14447 14517 14546
refl 14495
law 14548
subst 14497 14494 14447 14547 14549
+ 1 14314
= 14315 14551
+ 1125 14494
refl 14553
law 14554
subst 14552 1125 901 14379 14555
subst 14323 14495 14448 14550 14556
subst 14323 14448 14326 14492 14557
subst 14323 14326 14327 14445 14558
subst 14317 113 17 14322 14559
subst 14307 655 127 14312 14560
mp 14303 14304 14561
intro 14562
mp 14300 1276 14563
intro 14564
gen 14565
mp 116 1276 14566
intro 14567
dne 14568
mp 14296 1276 14569
intro 14570
gen 14571
mp 131 1276 14572
intro 14573
dne 14574
intro 14575
intro 14576
gen 14577
gen 14578
gen 14579
gen 14580
mp 158 14292 14581
intro 14582
+ 3448 1
= 14584 133
imp 14585 89
all 14586
imp 14587 89
+ 1128 1
= 14589 3448
imp 14590 89
all 14591
imp 14592 89
+ 3448 8
= 14594 133
spec 14591 8 1276
+ 1128 18
= 14597 3484
+ 7837 1
= 14597 14599
= 14597 1
+ 5 3509
+ 1 14602
+ 655 113
+ 7837 3536
= 1 14605
= 14605 1
+ 14331 3484
+ 14333 14257
= 14609 1
+ 1 3509
+ 5 14611
spec 32 3509 8300
+ 225 3484
+ 5 14614
+ 362 14257
+ 17 14616
= 14617 25
= 14616 1
+ 1 3448
+ 5 1128
= 14621 8
spec 8153 112 8154
refl 14620
law 14624
subst 14622 3448 3509 14623 14625
+ 698 8
+ 5 2373
= 14627 14628
all 14629
spec 34 225 1276
spec 14630 1 14631
spec 3476 112 14632
subst 14619 14620 14611 14626 14633
refl 14615
law 14635
subst 14618 14614 14611 14634 14636
+ 14333 1
+ 17 2364
= 14638 14639
spec 7950 225 7951
spec 14640 3484 14641
subst 14610 14615 14612 14637 14642
subst 14610 14612 14603 14613 14643
+ 14331 113
+ 14333 3536
= 14646 14638
refl 14645
law 14648
subst 14647 113 3484 13901 14649
+ 1 3536
= 14605 14651
refl 14604
law 14653
subst 14652 655 14331 14439 14654
subst 14607 14645 14608 14650 14655
subst 14607 14608 14603 14644 14656
subst 14606 14604 14603 14657 14654
+ 3509 13
+ 127 362
+ 14660 8002
= 14661 1
+ 1 14331
+ 112 14663
+ 5 14333
+ 127 14665
= 14666 1
+ 112 14331
+ 1 14668
+ 127 14333
+ 5 14670
= 14671 8
+ 127 25
= 14673 14243
spec 8440 5 8441
spec 14674 225 14675
refl 14669
law 14677
subst 14672 14668 14602 14676 14678
spec 3519 14331 8448
subst 14667 14669 14603 14679 14680
+ 225 13
+ 112 14682
+ 362 8002
+ 127 14684
= 14685 128
= 14684 1
+ 1 655
+ 5 7837
= 14689 8
refl 14688
law 14691
subst 14690 655 14331 14439 14692
spec 3476 5 14632
subst 14687 14688 14663 14693 14694
refl 14683
law 14696
subst 14686 14682 14663 14695 14697
+ 14660 1
+ 127 2364
= 14699 14700
+ 655 1
= 14702 8437
all 14703
spec 23 112 1276
spec 14704 225 14705
spec 14701 13 14706
subst 14662 14683 14664 14698 14707
subst 14662 14664 14603 14681 14708
+ 3509 8
+ 14660 18
= 14711 14699
refl 14710
law 14713
subst 14712 8 13 8242 14714
+ 1 18
= 14597 14716
refl 14594
law 14718
subst 14717 3448 3509 14623 14719
subst 14601 14710 14659 14715 14720
subst 14601 14659 14603 14709 14721
subst 14601 14603 14604 14658 14722
subst 14600 113 17 14322 14723
subst 14598 655 127 14312 14724
mp 14595 14596 14725
intro 14726
mp 14593 1276 14727
intro 14728
gen 14729
mp 116 1276 14730
intro 14731
dne 14732
mp 14588 1276 14733
intro 14734
gen 14735
mp 131 1276 14736
intro 14737
dne 14738
intro 14739
intro 14740
gen 14741
gen 14742
gen 14743
gen 14744
mp 145 14583 14745
intro 14746
= 3517 17
spec 12670 8 1276
+ 225 18
= 14750 1
= 14750 13
= 1 6157
subst 14753 3536 112 1276 6291
refl 112
law 14755
subst 9793 112 3536 14754 14756
+ 1 14257
+ 6157 5
= 1 14759
= 14759 1
+ 6470 5
= 14762 1
+ 5 4874
spec 32 127 8300
+ 17 655
= 14766 25
spec 3465 1 3466
refl 3518
law 14769
subst 14767 128 4874 14768 14770
+ 6470 1
+ 17 2332
= 14772 14773
spec 7950 127 7951
spec 14774 1 14775
subst 14763 3518 14764 14771 14776
subst 14763 14764 14758 14765 14777
= 14759 13
spec 3465 5 3466
refl 3537
law 14781
subst 14779 3536 14257 14780 14782
subst 14761 14266 14758 14778 14783
subst 14760 3537 14758 14784 14782
+ 127 13
+ 225 8002
= 14787 1
+ 5 6157
= 14789 8
refl 14651
law 14791
subst 14790 3536 14257 14780 14792
spec 3477 1 3478
spec 8439 5 14794
subst 14788 14651 14758 14793 14795
= 14750 2332
refl 3517
law 14798
subst 14797 8 13 8242 14799
subst 14751 14786 14758 14796 14800
subst 14751 14758 3537 14785 14801
subst 14752 3536 112 14757 14802
subst 14751 113 17 14322 14803
mp 14748 14749 14804
intro 14805
mp 12672 1276 14806
intro 14807
gen 14808
mp 116 1276 14809
intro 14810
dne 14811
mp 7501 1276 14812
intro 14813
gen 14814
mp 116 1276 14815
intro 14816
dne 14817
intro 14818
intro 14819
gen 14820
gen 14821
gen 14822
mp 126 14747 14823
intro 14824
= 1799 1
spec 106 0 1276
= 1801 1
subst 14828 5 1 1276 1805
mp 14826 14827 14829
intro 14830
intro 14831
gen 14832
gen 14833
mp 111 14825 14834
intro 14835
= 4703 193
spec 100 51 1276
= 1 6
subst 14839 193 447 10591 14054
subst 10576 447 193 14840 10574
mp 14837 14838 14841
intro 14842
gen 14843
mp 103 14836 14844
intro 14845
spec 95 1 1276
spec 3 1 1276
mp 3 14847 14848
intro 14849
gen 14850
mp 98 14846 14851
intro 14852
= 10577 1
spec 90 0 1276
mp 14854 14855 10581
intro 14856
gen 14857
mp 93 14853 14858
intro 14859
* 69 193
* 5 193
* 17 14862
= 14861 14863
imp 84 14864
all 14865
* 59 0
* 1 0
* 5 14868
= 14867 14869
ind 84
* 69 0
= 14872 1
* 5 0
= 4085 70
= 1 14874
mul0 1
law 14877
refl 14868
law 14879
subst 14876 14868 0 14878 14880
refl 14874
law 14882
subst 14875 0 14868 14881 14883
= 1 4085
mul0 5
law 14886
subst 14885 14874 0 14887 14883
subst 2432 14874 14869 14884 14888
mul0 59
law 14890
subst 14873 0 14869 14889 14891
mp 14870 14871 14892
* 548 6
= 14894 1
+ 82 69
* 548 5
+ 14897 548
= 14898 1
+ 83 69
+ 11219 548
= 14901 1
+ 59 5
* 17 14903
+ 69 17
* 112 14905
= 14906 469
* 17 6
= 1 14908
mulS 5 1
law 14910
refl 14862
law 14912
subst 14909 14862 14903 14911 14913
refl 14904
law 14915
subst 14907 14903 14862 14914 14916
= 1 14906
+ 69 1
* 112 14919
+ 11219 469
= 14920 14921
spec 8867 59 8868
spec 14922 5 14923
subst 14918 14904 14900 14924 14916
subst 14902 14904 14863 14917 14925
= 14898 10350
refl 14896
law 14928
subst 14927 82 83 1276 14929
subst 14899 14900 14863 14926 14930
mulS 69 1
law 14932
subst 14895 14896 14863 14931 14933
intro 14934
gen 14935
mp 14866 14893 14936
gen 14937
gen 14938
mp 87 14860 14939
intro 14940
+ 112 17
* 14942 5
= 14943 1
* 1 18
* 5 14942
= 14946 1
+ 4871 64
+ 4692 8673
= 14949 1
+ 70 64
+ 148 8673
= 14952 4023
spec 66 1 1276
spec 65 5 14954
refl 14951
law 14956
subst 14953 64 59 14955 14957
+ 1 8673
= 14949 14959
spec 65 17 14954
refl 14948
law 14962
subst 14960 4871 70 14961 14963
subst 14950 14951 77 14958 14964
* 5 113
+ 4692 59
= 14966 14967
spec 73 17 8097
spec 14968 5 14969
subst 14947 14948 77 14965 14970
* 14942 1
* 1 14942
= 14972 14973
spec 66 18 1276
spec 14974 1 14975
subst 14944 14945 77 14971 14976
gen 14977
gen 14978
gen 14979
mp 81 14941 14980
intro 14981
* 17 14078
* 17 193
+ 69 14984
= 14983 14985
imp 72 14986
all 14987
* 5 10577
+ 59 14874
= 14989 14990
ind 72
* 17 1799
= 14993 1
= 69 1
+ 59 0
+ 69 0
= 14997 14919
refl 14996
law 14999
subst 14998 0 14874 14888 15000
= 1 14997
add0 59
law 15003
subst 15002 14996 59 15004 15000
subst 14995 14996 14990 15001 15005
= 14993 70
refl 14989
law 15008
subst 15007 10577 1 10581 15009
subst 14994 59 14990 15006 15010
mp 14991 14992 15011
* 112 14092
= 15013 1
* 17 9
s 18
* 112 15016
= 15017 1
+ 68 17
* 112 18
+ 15020 112
= 15021 1
+ 71 17
+ 548 148
+ 15024 112
= 15025 1
+ 70 17
+ 69 15027
+ 148 112
+ 548 15029
+ 548 1
= 15030 15031
* 112 6
= 1 15033
mulS 17 1
law 15035
refl 14984
law 15037
subst 15034 14984 15027 15036 15038
refl 15028
law 15040
subst 15032 15027 14984 15039 15041
+ 15024 1
+ 548 4023
= 15043 15044
+ 3058 5
+ 15046 1
+ 3058 8
= 15047 15048
all 15049
spec 23 69 1276
spec 15050 70 15051
spec 15045 17 15052
subst 15026 15028 14985 15042 15053
= 15021 3484
refl 15019
law 15056
subst 15055 68 71 1276 15057
subst 15022 15023 14985 15054 15058
mulS 17 8
law 15060
subst 15018 15019 14985 15059 15061
= 15013 469
addS 5 1
law 15064
refl 14983
law 15066
subst 15063 14078 9 15065 15067
subst 15014 15015 14985 15062 15068
intro 15069
gen 15070
mp 14988 15012 15071
gen 15072
gen 15073
mp 75 14982 15074
intro 15075
= 14862 12080
imp 65 15077
all 15078
= 14868 48
ind 65
= 14874 1
* 0 5
= 1 15083
spec 49 1 1276
refl 48
law 15086
subst 15084 48 0 15085 15087
subst 15082 0 48 15088 14878
mp 15080 15081 15089
= 14908 1
= 14905 1
+ 64 5
* 6 17
= 1 15094
spec 62 1 1276
spec 61 5 15096
refl 12080
law 15098
subst 15095 12080 15093 15097 15099
= 14905 42
refl 14903
law 15102
subst 15101 59 64 1276 15103
subst 15092 15093 12080 15100 15104
subst 15091 14903 12080 15105 14911
intro 15106
gen 15107
mp 15079 15090 15108
gen 15109
mp 67 15076 15110
intro 15111
* 6 193
+ 14862 193
= 15113 15114
imp 61 15115
all 15116
+ 14868 0
= 12222 15118
ind 61
= 12226 1
+ 14874 0
= 1 15122
add0 14868
law 15124
refl 15118
law 15126
subst 15123 15118 14868 15125 15127
subst 2432 14868 15118 15128 14881
subst 15121 0 15118 15129 12230
mp 15119 15120 15130
* 168 6
= 15132 1
+ 10800 168
= 15134 1
+ 60 6
+ 69 5
+ 15137 168
= 15138 1
+ 60 5
s 15140
+ 15137 17
s 15142
= 15143 1
+ 14903 1
s 15145
+ 14905 5
s 15147
= 15148 1
+ 14903 193
+ 14905 6
= 15151 14080
refl 15150
law 15153
subst 15152 14903 14862 14914 15154
= 1 15151
addS 14903 1
law 15157
subst 15156 15150 15146 15158 15154
subst 15149 15150 15114 15155 15159
= 15143 193
+ 15137 1
+ 14919 5
= 15162 15163
+ 638 1
+ 15031 5
= 15165 15166
all 15167
spec 29 59 1276
spec 15168 1 15169
spec 15164 5 15170
refl 15141
law 15172
subst 15161 15140 15145 15171 15173
subst 15144 15146 15114 15160 15174
addS 60 5
law 15176
subst 15139 15141 15114 15175 15177
= 15134 14084
subst 15179 58 60 1276 12353
subst 15135 15136 15114 15178 15180
mulS 6 1
law 15182
subst 15133 12351 15114 15181 15183
intro 15184
gen 15185
mp 15117 15131 15186
gen 15187
mp 63 15112 15188
intro 15189
* 51 193
= 15191 193
imp 56 15192
all 15193
* 51 0
= 15195 0
ind 56
mul0 51
law 15198
mp 15196 15197 15199
* 51 6
= 15201 1
+ 55 51
+ 343 51
= 15204 1
+ 55 0
s 15206
+ 343 0
s 15208
= 15209 1
s 55
= 344 193
refl 15211
law 15213
subst 15212 55 1 1276 15214
= 15209 193
add0 55
law 15217
refl 15207
law 15219
subst 15216 15206 55 15218 15220
subst 15210 15211 193 15215 15221
addS 55 0
law 15223
subst 15205 15207 193 15222 15224
mulS 51 1
law 15226
subst 15202 15203 193 15225 15227
intro 15228
gen 15229
mp 15194 15200 15230
mp 57 15190 15231
intro 15232
= 8044 1
+ 14868 1
+ 14874 5
= 15236 1
= 15236 13
refl 15235
law 15239
subst 15238 14868 0 14878 15240
subst 15237 2 1 14848 15241
mulS 1 0
law 15243
subst 15234 15235 1 15242 15244
gen 15245
mp 54 15233 15246
intro 15247
* 0 193
= 15249 0
imp 49 15250
all 15251
* 0 0
= 15253 0
ind 49
mul0 0
law 15256
mp 15254 15255 15257
* 0 6
= 15259 1
+ 48 0
+ 15083 0
= 15262 1
add0 48
law 15264
subst 15263 48 0 1276 15265
mulS 0 1
law 15267
subst 15260 15261 0 15266 15268
intro 15269
gen 15270
mp 15252 15258 15271
mp 50 15248 15272
intro 15273
= 113 25
imp 15275 3927
= 128 8
= 127 5
imp 15277 15278
all 15279
spec 40 17 1276
spec 15280 5 15281
spec 15276 1 15282
= 135 1
= 14140 1
spec 14 5 10573
subst 15285 13 8 15286 1276
subst 15284 42 8 15287 14176
mp 36 15283 15288
intro 15289
gen 15290
gen 15291
gen 15292
mp 47 15274 15293
intro 15294
+ 17 193
= 15296 14078
imp 15297 37
imp 38 15298
all 15299
= 1799 10577
imp 15301 104
ind 38
subst 14828 10577 1 10581 1276
subst 3826 1799 1 15304 14097
intro 15305
mp 15302 15303 15306
= 14135 9
inj 25 8
law 15309
+ 112 6
= 15311 1
subst 15312 14078 9 15065 1276
= 1 15311
addS 17 1
law 15315
refl 15296
law 15317
subst 15314 15296 14135 15316 15318
subst 14138 15296 9 15313 15319
mp 15308 15310 15320
mp 36 1276 15321
intro 15322
intro 15323
gen 15324
mp 15300 15307 15325
gen 15326
gen 15327
mp 41 15295 15328
intro 15329
+ 112 18
= 15331 1
+ 14942 5
= 15333 1
+ 8002 1
+ 17 112
+ 15336 1
= 15337 8718
spec 7950 17 7951
spec 15338 1 15339
= 15333 13
spec 3485 5 3486
refl 19
law 15343
subst 15341 18 8002 15342 15344
subst 15334 15335 31 15340 15345
= 1 15333
+ 14942 1
= 15348 8717
spec 3539 5 3540
spec 15349 1 15350
subst 15347 19 20 15351 15344
subst 15332 19 31 15346 15352
gen 15353
gen 15354
gen 15355
mp 35 15330 15356
intro 15357
+ 17 13
+ 135 17
= 1 15360
spec 3539 1 3540
spec 7949 5 15362
refl 26
law 15364
subst 15361 26 15359 15363 15365
= 15331 113
refl 20
law 15368
subst 15367 8 13 8242 15369
subst 15332 15359 26 15366 15370
subst 15334 20 26 15371 15351
gen 15372
gen 15373
gen 15374
mp 30 15358 15375
intro 15376
+ 18 193
+ 17 14078
= 15378 15379
imp 21 15380
all 15381
+ 8 0
+ 5 10577
= 15383 15384
ind 21
+ 18 0
= 15387 1
= 18 25
= 1 1799
refl 10577
law 15391
subst 15390 10577 1 10581 15392
refl 8
law 15394
subst 15389 1 10577 15393 15395
add0 8
law 15397
subst 15388 8 15384 15396 15398
mp 15385 15386 15399
+ 14942 6
= 15401 1
s 19
s 15333
= 15404 1
s 20
s 15331
= 15407 1
+ 17 9
+ 112 15016
= 15410 113
= 1 14092
subst 15412 14078 9 15065 14108
refl 15409
law 15414
subst 15411 9 14078 15413 15415
= 1 15410
addS 17 8
law 15418
subst 15417 15409 15406 15419 15415
subst 15408 15409 15379 15416 15420
= 15404 193
refl 15403
law 15423
subst 15422 19 20 1276 15424
subst 15405 15406 15379 15421 15425
addS 18 1
law 15427
subst 15402 15403 15379 15426 15428
intro 15429
gen 15430
mp 15382 15400 15431
gen 15432
gen 15433
mp 24 15377 15434
intro 15435
= 14078 10540
imp 14 15437
all 15438
= 10577 2
ind 14
+ 0 5
= 1 15442
refl 2
law 15444
subst 15443 2 1 14848 15445
subst 14826 1 2 15446 10581
mp 15440 15441 15447
= 15016 1
s 13
= 1 10543
spec 11 1 1276
spec 10 5 15452
subst 15451 10540 15450 15453 10593
= 15016 193
refl 9
law 15456
subst 15455 8 13 1276 15457
subst 15449 15450 10540 15454 15458
subst 14093 9 10540 15459 15065
intro 15460
gen 15461
mp 15439 15448 15462
gen 15463
mp 16 15436 15464
intro 15465
+ 6 193
s 14078
= 15467 15468
imp 10 15469
all 15470
+ 193 0
= 15472 10578
ind 10
+ 6 0
= 15475 1
subst 14031 1 10577 15393 14054
add0 193
law 15478
subst 15476 193 10578 15477 15479
mp 15473 15474 15480
+ 168 6
= 15482 1
s 7
s 10546
= 15485 1
s 9
s 15016
= 15488 193
refl 15487
law 15490
subst 15489 9 14078 15413 15491
= 15485 193
refl 15484
law 15494
subst 15493 7 9 1276 15495
subst 15486 15487 15468 15492 15496
addS 6 1
law 15498
subst 15483 15484 15468 15497 15499
intro 15500
gen 15501
mp 15471 15481 15502
gen 15503
mp 12 15466 15504
intro 15505
+ 0 193
= 15507 193
imp 3 15508
all 15509
+ 0 0
= 15511 0
ind 3
add0 0
law 15514
mp 15512 15513 15515
+ 0 6
= 15517 1
s 2
s 15442
= 15520 193
refl 15519
law 15522
subst 15521 2 1 1276 15523
addS 0 1
law 15525
subst 15518 15519 193 15524 15526
intro 15527
gen 15528
mp 15510 15516 15529
mp 4 15506 15530"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2))))))) :=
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
