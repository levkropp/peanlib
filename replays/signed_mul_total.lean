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
* 0 1
z
= 2 3
v n5
v n3
* 5 6
v n4
v n2
* 8 9
+ 7 10
+ 11 1
* 8 6
* 5 9
+ 13 14
+ 15 0
= 12 16
bot
imp 17 18
imp 4 19
imp 20 18
imp 21 18
all 22
imp 23 18
imp 24 18
all 25
imp 26 18
all 27
all 28
all 29
all 30"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
* 0 1
= 39 1
all 40
* 1 0
= 42 1
all 43
s 1
* 0 45
= 46 0
all 47
* 45 0
= 49 0
all 50
* 9 0
* 8 0
+ 53 0
= 52 54
all 55
all 56
* 0 8
= 53 58
all 59
all 60
* 20 11
* 20 8
* 20 0
+ 63 64
= 62 65
all 66
all 67
all 68
* 21 0
+ 64 53
= 70 71
all 72
all 73
all 74
* 63 0
* 20 53
= 76 77
all 78
all 79
all 80
= 5 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 28 8
imp 88 83
all 89
imp 90 83
s 20
+ 92 0
= 93 9
imp 94 83
all 95
imp 96 83
imp 91 97
all 98
all 99
= 0 1
imp 101 83
s 0
= 8 103
imp 104 83
all 105
imp 106 83
imp 102 107
all 108
imp 91 83
= 11 20
imp 111 83
all 112
imp 113 83
imp 110 114
all 115
all 116
= 53 1
v n3
+ 119 0
= 120 21
imp 121 83
imp 118 122
imp 123 83
imp 124 83
all 125
imp 126 83
imp 127 83
all 128
imp 129 83
all 130
all 131
v n6
v n4
* 133 134
v n5
* 136 119
+ 135 137
+ 138 0
= 139 21
imp 140 83
imp 118 141
imp 142 83
imp 143 83
all 144
imp 145 83
imp 146 83
all 147
imp 148 83
* 119 0
+ 63 150
* 119 8
+ 152 64
hyp
spec 131 153 154
spec 149 151 155
gen 156
gen 157
gen 158
gen 159
intro 160
imp 114 83
+ 134 0
+ 119 8
= 163 164
imp 165 83
imp 118 166
imp 167 83
imp 168 83
all 169
imp 170 83
imp 171 83
all 172
imp 173 83
+ 20 1
= 120 175
imp 176 83
imp 43 177
imp 178 83
imp 179 83
all 180
imp 181 83
spec 172 1 154
+ 8 1
= 28 184
imp 185 83
imp 43 186
imp 187 83
spec 180 0 154
spec 43 0 154
mp 43 154 190
= 164 0
= 0 175
spec 3 8 154
refl 184
law 195
subst 193 184 8 194 196
subst 192 8 184 197 154
mp 185 191 198
intro 199
mp 188 189 200
intro 201
mp 182 183 202
intro 203
mp 174 154 204
mp 83 154 205
intro 206
gen 207
mp 90 154 208
intro 209
dne 210
intro 211
spec 116 0 154
spec 115 8 213
mp 162 214 154
mp 91 212 215
intro 216
spec 172 0 154
= 175 11
imp 219 83
imp 40 220
imp 221 83
spec 125 1 154
spec 40 0 154
mp 40 154 224
+ 119 1
= 226 0
= 0 21
refl 11
law 229
subst 228 11 20 154 230
spec 3 20 154
subst 227 20 11 231 232
mp 219 225 233
intro 234
mp 222 223 235
intro 236
mp 127 218 237
intro 238
mp 174 154 239
mp 83 154 240
intro 241
gen 242
mp 113 154 243
intro 244
dne 245
intro 246
mp 162 217 247
intro 248
dne 249
gen 250
gen 251
mp 132 161 252
intro 253
= 93 8
imp 255 83
all 256
imp 257 83
imp 258 83
= 11 92
imp 260 83
all 261
imp 262 83
imp 259 263
all 264
imp 116 265
all 266
imp 86 83
= 11 1
imp 269 83
all 270
imp 271 83
imp 268 272
all 273
ind 116
spec 86 0 154
mp 86 154 276
intro 277
dne 278
intro 279
gen 280
mp 274 275 281
spec 108 0 154
mp 102 283 154
s 119
= 28 285
imp 286 83
all 287
imp 288 83
s 134
= 11 290
imp 291 83
all 292
imp 293 83
= 0 20
refl 8
law 296
subst 295 8 103 154 297
= 11 119
imp 299 83
all 300
imp 301 83
spec 99 0 154
spec 98 20 303
= 120 8
imp 305 83
all 306
imp 307 83
imp 308 83
= 163 8
imp 310 83
all 311
imp 312 83
imp 313 83
= 11 134
imp 315 83
all 316
imp 317 83
imp 314 318
spec 319 0 154
+ 285 0
= 321 20
imp 322 83
all 323
imp 324 83
+ 290 0
= 326 8
imp 327 83
all 328
imp 329 83
= 326 9
imp 331 83
all 332
imp 333 83
imp 313 334
spec 99 20 154
spec 335 0 336
mp 308 337 154
subst 330 103 8 298 338
mp 325 154 339
intro 340
mp 309 320 341
mp 302 304 342
subst 294 103 8 298 343
mp 289 154 344
intro 345
gen 346
mp 106 284 347
intro 348
dne 349
mp 263 154 350
intro 351
= 11 285
imp 353 83
all 354
imp 355 83
= 0 8
refl 0
law 358
subst 357 0 1 154 359
spec 86 9 154
subst 356 1 0 360 361
mp 263 154 362
intro 363
mp 102 352 364
intro 365
dne 366
intro 367
gen 368
intro 369
gen 370
mp 267 282 371
mp 117 254 372
intro 373
= 103 1
imp 375 83
= 9 103
imp 377 83
all 378
imp 379 83
imp 376 380
imp 108 381
all 382
= 1 1
imp 384 83
= 1 103
imp 386 83
all 387
imp 388 83
imp 385 389
ind 108
refl 1
law 392
mp 384 154 393
intro 394
dne 395
intro 396
mp 390 391 397
= 103 103
spec 378 0 154
refl 103
law 401
mp 399 400 402
intro 403
intro 404
intro 405
gen 406
mp 383 398 407
mp 109 374 408
intro 409
= 321 92
imp 411 83
all 412
imp 413 83
spec 412 0 154
+ 285 8
= 416 103
= 0 164
refl 28
law 419
subst 418 28 8 154 420
subst 295 8 28 421 297
= 416 0
+ 0 20
+ 45 424
s 28
s 164
= 0 427
= 427 0
+ 424 45
+ 8 119
+ 431 45
= 432 0
+ 45 20
+ 0 434
+ 45 0
+ 8 436
+ 45 11
= 437 438
spec 37 0 154
spec 36 45 440
spec 439 20 441
+ 20 45
+ 0 443
+ 119 45
+ 8 445
= 446 11
+ 0 119
= 120 448
spec 18 20 154
spec 449 45 450
refl 444
law 452
subst 447 443 434 451 453
+ 431 0
+ 8 120
= 455 456
spec 26 0 154
spec 25 20 458
spec 457 45 459
subst 433 444 435 454 460
subst 433 435 425 442 461
s 424
= 0 432
+ 424 1
s 465
+ 431 1
s 467
= 468 103
add0 424
law 470
refl 466
law 472
subst 469 465 424 471 473
addS 424 1
law 475
subst 433 466 463 474 476
refl 430
law 478
subst 464 430 463 477 479
= 427 103
spec 449 0 450
refl 426
law 483
subst 481 28 424 482 484
subst 429 463 430 480 485
subst 429 430 425 462 486
subst 428 426 425 487 484
+ 434 0
+ 45 119
+ 490 8
= 491 0
+ 45 28
+ 45 164
= 494 436
refl 493
law 496
subst 495 28 424 482 497
+ 490 0
+ 45 120
= 499 500
+ 45 8
+ 502 0
= 503 438
all 504
spec 26 45 154
spec 505 20 506
spec 501 0 507
subst 492 493 425 498 508
= 416 16
= 285 0
= 0 445
= 445 0
s 175
s 226
= 515 103
add0 20
law 517
refl 514
law 519
subst 516 175 20 518 520
addS 20 1
law 522
subst 513 514 92 521 523
refl 443
law 525
subst 512 443 92 524 526
subst 511 443 434 451 527
refl 93
law 529
subst 510 92 434 528 530
subst 423 489 425 509 531
subst 423 425 426 488 532
subst 417 28 8 422 533
mp 94 415 534
intro 535
mp 414 154 536
intro 537
gen 538
mp 90 154 539
intro 540
dne 541
intro 542
gen 543
gen 544
mp 100 410 545
intro 546
spec 84 0 154
spec 6 0 154
mp 6 548 549
intro 550
gen 551
mp 87 547 552
intro 553
* 63 103
* 8 103
* 20 556
= 555 557
imp 78 558
all 559
* 53 1
* 8 39
= 561 562
ind 78
* 63 1
= 565 0
= 1 0
* 8 1
* 20 1
= 569 64
= 0 568
mul0 0
law 572
refl 39
law 574
subst 571 39 1 573 575
refl 568
law 577
subst 570 1 39 576 578
= 0 569
mul0 8
law 581
subst 580 568 1 582 578
subst 567 568 562 579 583
mul0 53
law 585
subst 566 1 562 584 586
mp 563 564 587
* 119 20
* 589 9
= 590 0
+ 76 63
* 589 8
+ 593 589
= 594 0
+ 77 63
* 119 63
+ 597 589
= 598 0
+ 53 8
* 20 600
+ 63 20
* 119 602
= 603 150
* 20 9
= 0 605
mulS 8 0
law 607
refl 556
law 609
subst 606 556 600 608 610
refl 601
law 612
subst 604 600 556 611 613
= 0 603
+ 63 0
* 119 616
+ 597 150
= 617 618
* 134 11
* 134 8
* 134 0
+ 621 622
= 620 623
all 624
spec 68 20 154
spec 625 53 626
spec 619 8 627
subst 615 601 596 628 613
subst 599 601 557 614 629
+ 0 589
= 594 631
refl 592
law 633
subst 632 76 77 154 634
subst 595 596 557 630 635
mulS 63 0
law 637
subst 591 592 557 636 638
intro 639
gen 640
mp 560 588 641
gen 642
gen 643
mp 81 554 644
intro 645
+ 119 20
* 647 8
= 648 0
* 0 21
* 8 647
= 651 0
* 0 20
+ 653 58
* 8 119
* 8 20
+ 655 656
= 657 0
+ 64 58
+ 152 656
+ 152 0
= 660 661
spec 60 0 154
spec 59 8 663
refl 659
law 665
subst 662 58 53 664 666
+ 0 656
= 657 668
spec 59 20 663
refl 654
law 671
subst 669 653 64 670 672
subst 658 659 71 667 673
* 8 120
+ 655 53
= 675 676
spec 68 0 154
spec 67 20 678
spec 677 8 679
subst 652 654 71 674 680
* 647 0
* 0 647
= 682 683
spec 60 21 154
spec 684 0 685
subst 649 650 71 681 686
gen 687
gen 688
gen 689
mp 75 646 690
intro 691
+ 8 103
* 20 693
* 20 103
+ 63 695
= 694 696
imp 66 697
all 698
* 8 2
+ 53 568
= 700 701
ind 66
* 20 184
= 704 0
= 63 0
+ 53 1
+ 63 1
= 708 616
refl 707
law 710
subst 709 1 568 583 711
= 0 708
add0 53
law 714
subst 713 707 53 715 711
subst 706 707 701 712 716
= 704 64
add0 0
law 719
refl 700
law 721
subst 718 2 0 720 722
subst 705 53 701 717 723
mp 702 703 724
+ 20 9
* 119 726
= 727 0
* 20 12
s 21
* 119 730
= 731 0
+ 62 20
* 119 21
+ 734 119
= 735 0
+ 65 20
+ 589 152
+ 738 119
= 739 0
+ 64 20
+ 63 741
+ 152 119
+ 589 743
+ 589 0
= 744 745
* 119 9
= 0 747
mulS 20 0
law 749
refl 695
law 751
subst 748 695 741 750 752
refl 742
law 754
subst 746 741 695 753 755
+ 738 0
+ 589 661
= 757 758
* 134 119
+ 760 8
+ 761 0
+ 760 11
= 762 763
all 764
spec 26 63 154
spec 765 64 766
spec 759 20 767
subst 740 742 696 756 768
= 735 448
refl 733
law 771
subst 770 62 65 154 772
subst 736 737 696 769 773
mulS 20 11
law 775
subst 732 733 696 774 776
= 727 150
addS 8 0
law 779
refl 694
law 781
subst 778 693 12 780 782
subst 728 729 696 777 783
intro 784
gen 785
mp 699 725 786
gen 787
gen 788
mp 69 692 789
intro 790
* 103 8
= 556 792
imp 59 793
all 794
= 39 42
ind 59
= 568 0
* 1 8
= 0 799
refl 42
law 801
subst 800 42 1 190 802
subst 798 1 42 803 573
mp 796 797 804
= 605 0
= 602 0
+ 58 8
* 9 20
= 0 809
spec 56 0 154
spec 55 8 811
refl 792
law 813
subst 810 792 808 812 814
= 602 424
refl 600
law 817
subst 816 53 58 154 818
subst 807 808 792 815 819
subst 806 600 792 820 608
intro 821
gen 822
mp 795 805 823
gen 824
mp 61 791 825
intro 826
* 9 103
+ 556 103
= 828 829
imp 55 830
all 831
* 103 1
+ 39 1
= 833 834
ind 55
* 9 1
= 837 0
+ 568 1
= 0 839
add0 39
law 841
refl 834
law 843
subst 840 834 39 842 844
subst 567 39 834 845 576
mul0 103
law 847
subst 838 1 834 846 848
mp 835 836 849
* 92 9
= 851 0
+ 52 9
* 92 8
+ 854 92
= 855 0
+ 54 9
+ 63 8
+ 858 92
= 859 0
+ 54 8
s 861
+ 858 20
s 863
= 864 0
+ 600 0
s 866
+ 602 8
s 868
= 869 0
+ 600 103
+ 602 9
+ 0 9
= 872 873
refl 871
law 875
subst 874 600 556 611 876
= 0 872
addS 600 0
law 879
subst 878 871 867 880 876
subst 870 871 829 877 881
= 864 103
+ 858 0
+ 616 8
= 884 885
+ 589 8
+ 887 0
+ 745 8
= 888 889
all 890
spec 32 53 154
spec 891 0 892
spec 886 8 893
refl 862
law 895
subst 883 861 866 894 896
subst 865 867 829 882 897
addS 54 8
law 899
subst 860 862 829 898 900
+ 0 92
= 855 902
refl 853
law 904
subst 903 52 54 154 905
subst 856 857 829 901 906
mulS 9 0
law 908
subst 852 853 829 907 909
intro 910
gen 911
mp 832 850 912
gen 913
mp 57 827 914
intro 915
* 45 103
= 917 103
imp 50 918
all 919
* 45 1
= 921 1
ind 50
mul0 45
law 924
mp 922 923 925
* 45 9
= 927 0
+ 49 45
* 45 8
+ 930 45
= 931 0
+ 49 1
s 933
+ 930 1
s 935
= 936 0
s 49
s 930
= 939 103
refl 938
law 941
subst 940 49 0 154 942
= 936 103
add0 49
law 945
refl 934
law 947
subst 944 933 49 946 948
subst 937 938 103 943 949
addS 49 1
law 951
subst 932 934 103 950 952
mulS 45 0
law 954
subst 928 929 103 953 955
intro 956
gen 957
mp 920 926 958
mp 51 916 959
intro 960
* 8 45
= 962 0
+ 39 0
+ 568 8
= 965 0
= 965 16
refl 964
law 968
subst 967 39 1 573 969
subst 966 5 0 549 970
mulS 0 1
law 972
subst 963 964 0 971 973
gen 974
mp 48 961 975
intro 976
* 1 103
= 978 1
imp 43 979
all 980
* 1 1
= 982 1
ind 43
mul0 1
law 985
mp 983 984 986
* 1 9
= 988 0
+ 42 1
+ 799 1
= 991 0
add0 42
law 993
subst 992 42 1 154 994
mulS 1 0
law 996
subst 989 990 1 995 997
intro 998
gen 999
mp 981 987 1000
mp 44 977 1001
intro 1002
gen 573
mp 41 1003 1004
intro 1005
+ 119 21
= 1007 0
+ 647 8
= 1009 0
+ 8 20
+ 1011 0
+ 20 119
+ 1013 0
+ 20 120
= 1014 1015
+ 164 0
+ 119 11
= 1017 1018
all 1019
spec 26 8 154
spec 1020 20 1021
spec 1016 0 1022
= 1009 16
spec 449 8 450
refl 22
law 1026
subst 1024 21 1011 1025 1027
subst 1010 1012 34 1023 1028
= 0 1009
+ 647 0
+ 119 28
= 1031 1032
+ 134 8
+ 1034 0
+ 134 11
= 1035 1036
all 1037
spec 26 20 154
spec 1038 8 1039
spec 1033 0 1040
subst 1030 22 23 1041 1027
subst 1008 22 34 1029 1042
gen 1043
gen 1044
gen 1045
mp 38 1006 1046
intro 1047
+ 20 16
+ 164 20
= 0 1050
spec 1038 0 1039
spec 1019 8 1052
refl 29
law 1054
subst 1051 29 1049 1053 1055
= 1007 120
= 28 424
spec 18 8 154
spec 1058 0 1059
refl 23
law 1061
subst 1057 11 16 1060 1062
subst 1008 1049 29 1056 1063
subst 1010 23 29 1064 1041
gen 1065
gen 1066
gen 1067
mp 33 1048 1068
intro 1069
+ 21 103
+ 20 693
= 1071 1072
imp 24 1073
all 1074
+ 11 1
+ 8 2
= 1076 1077
ind 24
+ 21 1
= 1080 0
= 21 28
= 0 184
refl 2
law 1084
subst 1083 2 0 720 1085
subst 1082 0 2 1086 230
add0 11
law 1088
subst 1081 11 1077 1087 1089
mp 1078 1079 1090
+ 647 9
= 1092 0
s 22
s 1009
= 1095 0
s 23
s 1007
= 1098 0
+ 20 12
+ 119 730
= 1101 120
= 0 726
refl 693
law 1104
subst 1103 693 12 780 1105
refl 1100
law 1107
subst 1102 12 693 1106 1108
= 0 1101
addS 20 11
law 1111
subst 1110 1100 1097 1112 1108
subst 1099 1100 1072 1109 1113
= 1095 103
refl 1094
law 1116
subst 1115 22 23 154 1117
subst 1096 1097 1072 1114 1118
addS 21 0
law 1120
subst 1093 1094 1072 1119 1121
intro 1122
gen 1123
mp 1075 1091 1124
gen 1125
gen 1126
mp 27 1070 1127
intro 1128
+ 103 8
= 693 1130
imp 17 1131
all 1132
= 2 5
ind 17
= 184 0
+ 1 8
= 0 1137
refl 5
law 1139
subst 1138 5 0 549 1140
subst 1136 0 5 1141 720
mp 1134 1135 1142
= 726 0
= 730 0
s 16
+ 9 20
= 0 1147
spec 14 0 154
spec 13 8 1149
refl 1130
law 1151
subst 1148 1130 1146 1150 1152
= 730 103
refl 12
law 1155
subst 1154 11 16 154 1156
subst 1145 1146 1130 1153 1157
subst 1144 12 1130 1158 780
intro 1159
gen 1160
mp 1133 1143 1161
gen 1162
mp 19 1129 1163
intro 1164
+ 9 103
s 693
= 1166 1167
imp 13 1168
all 1169
+ 103 1
s 2
= 1171 1172
ind 13
+ 9 1
= 1175 0
subst 377 0 2 1086 402
add0 103
law 1178
subst 1176 103 1172 1177 1179
mp 1173 1174 1180
+ 92 9
= 1182 0
s 10
+ 92 8
s 1185
= 1186 0
s 12
s 730
= 1189 103
refl 1188
law 1191
subst 1190 12 693 1106 1192
= 1186 103
refl 1184
law 1195
subst 1194 10 12 154 1196
subst 1187 1188 1167 1193 1197
addS 9 0
law 1199
subst 1183 1184 1167 1198 1200
intro 1201
gen 1202
mp 1170 1181 1203
gen 1204
mp 15 1165 1205
intro 1206
+ 1 103
= 1208 103
imp 6 1209
all 1210
+ 1 1
= 1212 1
ind 6
add0 1
law 1215
mp 1213 1214 1216
+ 1 9
= 1218 0
s 5
s 1137
= 1221 103
refl 1220
law 1223
subst 1222 5 0 154 1224
addS 1 0
law 1226
subst 1219 1220 103 1225 1227
intro 1228
gen 1229
mp 1211 1217 1230
mp 7 1207 1231
intro 1232
gen 720
mp 4 1233 1234"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((n4 * n5) = 0) → (((((n0 * n2) + (n1 * n3)) + n5) = (((n1 * n2) + (n0 * n3)) + n4)) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n4 * n5) = 0) ∧ ((((n0 * n2) + (n1 * n3)) + n5) = (((n1 * n2) + (n0 * n3)) + n4))))))))) :=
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
