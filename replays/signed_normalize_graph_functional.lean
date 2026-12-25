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
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
v n5
+ 9 1
v n4
+ 11 0
= 10 12
+ 9 6
+ 11 5
= 14 15
= 0 5
= 1 6
bot
imp 18 19
imp 17 20
imp 21 19
imp 16 22
imp 13 23
imp 8 24
imp 4 25
all 26
all 27
all 28
all 29
all 30
all 31"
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
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 9 0
* 8 0
+ 59 0
= 58 60
all 61
all 62
* 0 8
= 59 64
all 65
all 66
* 20 11
* 20 8
* 20 0
+ 69 70
= 68 71
all 72
all 73
all 74
* 21 0
+ 70 59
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
= 11 1
imp 118 101
all 119
all 120
v n3
+ 122 0
= 123 20
imp 124 83
all 125
imp 126 83
* 20 103
* 8 103
= 128 129
imp 130 40
imp 127 131
all 132
all 133
all 134
all 131
all 136
all 137
= 123 21
+ 8 20
+ 0 122
= 140 141
imp 139 142
all 143
all 144
all 145
all 146
v n5
+ 148 20
v n4
+ 150 122
= 149 151
+ 148 0
+ 150 8
= 153 154
imp 139 155
imp 152 156
all 157
all 158
all 159
all 160
all 161
all 162
= 59 1
= 8 1
imp 102 165
imp 164 166
all 167
all 168
* 122 20
= 170 1
= 122 8
= 20 0
imp 173 83
imp 172 174
imp 175 83
imp 139 176
imp 164 177
imp 171 178
all 179
all 180
all 181
all 182
+ 122 150
+ 20 148
= 184 185
* 150 122
= 187 1
= 70 1
+ 150 0
+ 122 20
= 190 191
= 150 20
= 122 0
imp 194 83
imp 193 195
imp 196 83
imp 192 197
imp 189 198
imp 188 199
* 148 150
= 201 1
= 148 8
= 150 0
imp 204 83
imp 203 205
imp 206 83
imp 155 207
imp 164 208
imp 202 209
all 210
v n6
* 212 20
= 213 1
+ 212 0
= 215 21
= 212 8
imp 217 174
imp 218 83
imp 216 219
imp 164 220
imp 214 221
all 222
all 223
hyp
spec 182 122 225
spec 224 20 226
spec 211 8 227
spec 200 0 228
mp 171 229 225
mp 164 230 225
mp 139 231 225
intro 232
+ 150 148
+ 122 212
= 234 235
= 215 149
imp 237 192
imp 236 238
+ 148 212
v n7
+ 150 241
= 240 242
+ 241 0
+ 212 8
= 244 245
imp 246 155
imp 243 247
all 248
+ 212 20
v n8
+ 148 251
= 250 252
+ 251 0
= 254 21
+ 148 8
= 215 256
imp 255 257
imp 253 258
all 259
all 260
+ 241 20
+ 212 122
= 262 263
imp 139 246
imp 264 265
all 266
all 267
all 268
+ 251 20
= 270 151
= 254 154
imp 139 272
imp 271 273
all 274
all 275
all 276
all 277
spec 162 122 225
spec 278 20 279
spec 269 148 280
spec 261 150 281
spec 249 8 282
spec 239 0 283
mp 186 284 225
mp 155 285 225
mp 139 233 286
intro 287
+ 148 150
= 215 289
+ 0 212
= 234 291
imp 290 292
+ 8 212
+ 0 241
= 294 295
imp 246 296
all 297
+ 0 251
= 140 299
imp 255 300
all 301
all 302
spec 146 148 225
spec 303 150 304
spec 298 122 305
spec 293 20 306
mp 152 307 225
mp 186 288 308
intro 309
intro 310
intro 311
intro 312
gen 313
gen 314
gen 315
gen 316
gen 317
gen 318
intro 319
= 122 1
imp 321 83
imp 165 83
= 20 1
= 154 0
= 45 20
= 0 122
refl 20
law 328
subst 327 20 1 225 329
spec 6 8 225
subst 326 1 20 330 331
subst 325 21 8 332 225
= 150 190
= 0 8
refl 0
law 336
subst 335 0 1 225 337
+ 150 1
= 0 339
+ 122 1
spec 3 122 225
refl 341
law 343
subst 340 341 122 342 344
subst 334 1 0 338 345
subst 204 123 8 333 346
mp 172 225 347
subst 194 1 0 338 225
mp 173 348 349
intro 350
intro 351
= 64 1
spec 168 0 225
spec 167 8 354
mp 353 355 225
mp 323 356 225
intro 357
* 8 20
= 359 0
spec 66 0 225
spec 65 8 361
subst 360 59 1 225 362
mp 353 358 363
mp 101 352 364
intro 365
* 20 122
= 367 1
* 122 0
= 369 1
imp 102 321
imp 370 371
spec 168 20 225
spec 372 122 373
mp 368 374 225
mp 322 375 225
intro 376
* 122 150
= 378 0
* 0 122
= 369 380
spec 66 20 225
spec 381 122 382
subst 379 170 1 225 383
mp 368 377 384
mp 324 366 385
mp 176 225 386
intro 387
= 141 1
spec 120 0 225
spec 119 122 390
mp 389 391 225
mp 321 225 392
intro 393
dne 394
intro 395
+ 8 150
= 397 0
= 45 1
= 5 1
= 0 20
refl 8
law 402
subst 401 8 1 225 403
spec 3 1 225
subst 400 1 8 404 405
subst 399 1 20 330 406
subst 325 21 1 407 225
spec 18 0 225
spec 17 122 409
subst 398 123 1 408 410
mp 389 396 411
intro 412
mp 324 413 385
mp 176 225 414
intro 415
mp 323 388 416
intro 417
dne 418
mp 176 225 419
intro 420
= 21 1
= 123 1
imp 423 101
spec 120 20 225
spec 424 8 425
mp 422 426 225
mp 165 225 427
intro 428
dne 429
intro 430
= 191 0
= 16 1
= 0 150
refl 122
law 435
subst 434 122 1 225 436
subst 400 1 0 338 405
subst 433 1 122 437 438
= 0 154
refl 123
law 441
subst 440 123 21 225 442
subst 432 123 1 439 443
mp 422 431 444
intro 445
mp 101 446 364
mp 176 225 447
intro 448
subst 204 1 8 404 225
mp 172 225 450
= 16 8
spec 6 0 225
subst 452 1 122 437 453
subst 432 123 0 454 443
= 122 123
= 0 341
+ 20 1
spec 3 20 225
refl 458
law 460
subst 457 458 20 459 461
subst 456 1 8 404 462
subst 194 21 0 455 463
mp 173 451 464
intro 465
mp 176 225 466
intro 467
mp 323 449 468
intro 469
dne 470
mp 176 225 471
intro 472
mp 322 421 473
intro 474
dne 475
intro 476
intro 477
intro 478
gen 479
gen 480
gen 481
gen 482
mp 183 320 483
intro 484
spec 108 0 225
mp 102 486 225
* 1 103
= 128 488
* 122 103
= 490 488
imp 491 321
* 150 103
= 493 129
= 150 8
imp 494 495
all 496
spec 137 20 225
spec 497 1 498
spec 492 0 499
mp 489 500 225
intro 501
* 122 9
= 503 0
= 170 0
* 1 9
= 0 506
spec 52 103 225
refl 488
law 509
subst 507 488 1 508 510
subst 505 1 488 511 225
= 503 369
subst 401 8 103 225 403
refl 128
law 515
subst 513 103 8 514 516
subst 504 69 488 512 517
mp 489 502 518
mp 324 225 519
intro 520
gen 521
mp 106 487 522
intro 523
dne 524
intro 525
intro 526
gen 527
gen 528
mp 169 485 529
intro 530
+ 153 191
+ 154 191
= 532 533
+ 245 0
+ 149 0
= 535 536
= 245 149
imp 537 538
+ 262 0
= 540 11
= 262 8
imp 541 542
all 543
spec 43 153 225
spec 544 154 545
spec 539 191 546
mp 534 547 225
intro 548
+ 245 151
= 550 0
+ 149 123
+ 263 154
= 553 0
+ 151 21
+ 289 191
= 556 0
+ 20 184
+ 8 558
+ 149 151
= 0 560
= 560 0
+ 20 122
+ 397 563
+ 185 184
= 565 0
+ 150 563
+ 8 567
+ 148 184
+ 20 569
= 570 28
= 569 0
+ 20 151
+ 122 289
= 574 123
+ 0 148
= 153 576
spec 18 150 225
spec 577 122 578
refl 573
law 580
subst 575 151 184 579 581
+ 148 123
+ 122 153
= 583 584
+ 212 11
+ 8 215
= 586 587
all 588
spec 37 150 225
spec 589 20 590
spec 585 122 591
subst 572 573 558 582 592
refl 568
law 594
subst 571 567 558 593 595
+ 185 0
+ 20 153
= 597 598
+ 122 8
+ 600 0
+ 122 11
= 601 602
all 603
spec 26 8 225
spec 604 150 605
spec 599 563 606
subst 566 568 559 596 607
+ 397 191
+ 185 151
= 610 597
+ 0 150
= 190 612
spec 18 122 225
spec 613 20 614
refl 609
law 616
subst 611 191 563 615 617
+ 0 151
= 560 619
spec 577 8 578
refl 533
law 622
subst 620 154 397 621 623
subst 562 609 564 618 624
subst 562 564 559 608 625
subst 561 533 559 626 623
+ 184 140
+ 234 563
= 629 0
+ 20 150
+ 8 631
+ 122 632
+ 122 148
+ 20 634
+ 150 635
= 636 0
+ 122 631
+ 8 638
+ 150 634
+ 20 640
= 641 28
+ 150 123
+ 122 190
= 643 644
+ 148 11
+ 8 153
= 646 647
all 648
spec 37 122 225
spec 649 20 650
spec 645 150 651
refl 639
law 653
subst 642 638 558 652 654
+ 150 28
+ 20 190
= 656 657
spec 649 8 650
spec 658 631 659
subst 637 639 559 655 660
+ 150 140
+ 122 662
+ 148 563
+ 150 664
= 665 190
= 664 0
+ 150 20
+ 8 668
+ 148 122
+ 20 670
= 671 28
spec 577 20 578
refl 669
law 674
subst 672 668 631 673 675
+ 148 28
= 677 598
spec 589 8 590
spec 678 20 679
subst 667 669 632 676 680
refl 663
law 682
subst 666 662 632 681 683
+ 234 0
+ 150 153
= 685 686
+ 256 0
= 688 646
all 689
spec 26 122 225
spec 690 150 691
spec 687 140 692
subst 630 663 633 684 693
subst 630 633 559 661 694
+ 184 21
+ 234 191
= 697 685
= 123 141
spec 18 20 225
spec 699 8 700
refl 696
law 702
subst 698 21 140 701 703
+ 0 191
= 556 705
refl 555
law 707
subst 706 151 184 579 708
subst 557 696 628 704 709
subst 557 628 559 695 710
subst 557 559 533 627 711
+ 0 154
= 713 556
= 0 263
refl 149
law 716
subst 715 149 151 225 717
+ 289 0
= 719 556
subst 720 21 123 443 708
subst 714 151 149 718 721
subst 554 555 533 712 722
+ 0 635
= 0 553
+ 185 141
+ 235 397
= 727 0
+ 0 634
+ 20 729
+ 8 123
= 602 731
+ 150 11
+ 8 190
= 733 734
all 735
spec 37 20 225
spec 736 0 737
spec 732 634 738
+ 148 141
+ 20 740
+ 212 397
+ 122 742
= 743 123
= 742 0
+ 0 670
+ 212 150
+ 8 747
= 748 11
= 215 291
spec 18 148 225
spec 750 122 751
refl 746
law 753
subst 749 670 634 752 754
+ 241 11
+ 8 244
= 756 757
all 758
spec 37 148 225
spec 759 0 760
spec 588 122 761
subst 745 746 729 755 762
refl 741
law 764
subst 744 740 729 763 765
+ 235 0
+ 122 215
= 767 768
+ 154 0
= 770 733
all 771
spec 26 20 225
spec 772 148 773
spec 769 141 774
subst 728 741 730 766 775
subst 728 730 724 739 776
+ 185 123
+ 235 154
= 779 767
spec 613 0 614
refl 778
law 782
subst 780 123 141 781 783
= 553 713
spec 750 20 751
refl 552
law 787
subst 785 149 185 786 788
subst 554 778 726 784 789
subst 554 726 724 777 790
subst 725 552 724 791 788
+ 576 563
+ 294 184
= 794 0
+ 0 664
+ 212 184
+ 8 797
= 798 11
= 797 0
+ 122 747
= 801 123
refl 671
law 803
subst 802 670 634 752 804
+ 212 123
= 806 768
spec 759 20 760
spec 807 122 808
subst 800 671 635 805 809
refl 796
law 811
subst 799 664 635 810 812
+ 294 0
= 814 587
spec 26 0 225
spec 25 148 816
spec 815 563 817
subst 795 796 724 813 818
+ 576 191
+ 294 151
= 821 814
refl 820
law 823
subst 822 191 563 615 824
= 550 619
spec 750 0 751
refl 532
law 828
subst 826 153 576 827 829
subst 551 820 793 825 830
subst 551 793 724 819 831
subst 551 724 552 792 832
subst 551 552 533 723 833
mp 534 549 834
intro 835
intro 836
gen 837
gen 838
gen 839
gen 840
gen 841
gen 842
mp 163 531 843
intro 844
= 563 0
subst 432 123 141 781 443
= 0 191
refl 21
law 849
subst 848 21 140 701 850
subst 846 21 141 847 851
intro 852
gen 853
gen 854
gen 855
gen 856
mp 147 845 857
intro 858
imp 127 83
= 129 128
= 28 122
imp 862 83
all 863
imp 864 83
= 123 150
imp 866 83
all 867
imp 868 83
= 128 490
= 20 122
imp 870 871
imp 869 872
= 190 20
imp 874 83
all 875
imp 876 83
= 490 129
imp 878 172
imp 877 879
all 880
spec 134 8 225
spec 881 20 882
spec 873 0 883
= 190 8
imp 885 83
all 886
imp 887 83
imp 888 83
= 11 150
imp 890 83
all 891
imp 892 83
imp 889 893
spec 116 20 225
spec 894 8 895
mp 860 896 225
mp 865 884 897
= 0 503
subst 899 128 129 225 516
mp 861 898 900
subst 401 8 20 901 403
mp 40 225 902
intro 903
= 190 122
imp 905 83
all 906
imp 907 83
= 490 128
= 122 20
imp 909 910
imp 908 911
= 153 20
imp 913 83
all 914
imp 915 83
imp 916 496
all 917
spec 134 20 225
spec 918 8 919
spec 912 0 920
mp 127 921 225
mp 130 922 225
mp 40 225 923
intro 924
mp 860 904 925
intro 926
dne 927
intro 928
gen 929
gen 930
gen 931
mp 138 859 932
intro 933
* 0 9
= 935 1
add0 122
law 937
subst 340 341 122 938 344
subst 334 1 0 338 939
subst 204 123 20 225 940
intro 941
+ 64 0
= 943 1
+ 359 0
= 945 1
imp 946 101
spec 120 64 225
spec 947 0 948
+ 359 8
= 950 0
* 8 92
= 0 952
mulS 0 8
law 954
refl 935
law 956
subst 953 935 943 955 957
subst 951 935 1 225 958
mp 944 949 959
mp 101 942 960
intro 961
+ 503 935
+ 503 1
= 963 964
+ 0 952
= 966 2
= 952 1
imp 967 968
s 122
* 20 970
+ 0 971
= 972 16
= 971 8
imp 973 974
all 975
spec 49 935 225
spec 976 1 977
spec 969 503 978
* 150 92
+ 980 952
= 981 0
* 123 9
* 154 92
= 984 0
* 20 9
* 122 92
= 987 0
+ 980 1
= 0 989
add0 503
law 991
refl 964
law 993
subst 990 964 503 992 994
= 0 980
refl 503
law 997
subst 996 503 986 225 998
subst 988 503 964 995 999
* 0 92
= 984 1001
refl 983
law 1003
subst 1002 123 20 225 1004
subst 985 986 964 1000 1005
* 8 122
+ 1007 122
+ 64 1008
+ 0 1009
= 0 984
+ 54 8
* 141 1012
+ 54 20
* 397 1014
= 1015 0
+ 0 64
+ 1017 1008
+ 8 359
+ 1019 0
+ 8 945
= 1020 1021
spec 25 64 816
spec 1022 1008 1023
* 0 1012
* 122 1012
+ 1025 1026
* 8 1014
* 150 1014
+ 1028 1029
= 1030 0
+ 1017 1026
+ 1019 1029
= 1033 1020
= 1029 0
+ 122 1007
spec 613 1007 614
* 122 54
* 122 8
+ 1038 1039
* 150 54
* 150 20
+ 1041 1042
= 1043 0
+ 122 1039
+ 150 1042
= 1046 190
* 150 0
* 0 150
= 1048 1049
spec 66 122 225
spec 1050 8 1051
refl 1045
law 1053
subst 1047 1039 1007 1052 1054
+ 0 1042
= 1043 1056
spec 56 122 225
refl 1040
law 1059
subst 1057 1038 122 1058 1060
subst 1044 1045 1036 1055 1061
+ 54 0
* 150 1063
+ 1041 1048
= 1064 1065
* 148 11
* 148 8
* 148 0
+ 1068 1069
= 1067 1070
all 1071
spec 74 122 225
spec 1072 54 1073
spec 1066 8 1074
subst 1035 1040 1036 1062 1075
subst 1035 1036 1008 1037 1076
refl 1032
law 1078
subst 1034 1026 1008 1077 1079
+ 0 1029
= 1030 1081
= 1028 0
+ 55 64
* 8 54
+ 1085 359
+ 0 359
= 1086 1087
spec 56 0 225
refl 1084
law 1090
subst 1088 55 0 1089 1091
* 8 1063
+ 1085 59
= 1093 1094
spec 74 0 225
spec 73 54 1096
spec 1095 8 1097
subst 1083 1084 1017 1092 1098
refl 1027
law 1100
subst 1082 1025 1017 1099 1101
subst 1031 1032 1018 1080 1102
* 397 0
+ 59 1048
= 1104 1105
spec 80 0 225
spec 79 122 1107
spec 1106 1012 1108
subst 1016 1027 1018 1103 1109
subst 1016 1018 1010 1024 1110
* 141 9
* 397 92
= 1113 1104
= 92 0
+ 8 54
= 28 45
spec 18 8 225
spec 1117 54 1118
+ 20 54
= 0 1120
= 1120 0
+ 8 1
s 1123
s 458
= 1125 103
add0 8
law 1127
refl 1124
law 1129
subst 1126 1123 8 1128 1130
addS 8 1
law 1132
subst 1122 1124 9 1131 1133
refl 1116
law 1135
subst 1121 1116 9 1134 1136
subst 1115 1116 1012 1119 1137
refl 1112
law 1139
subst 1114 9 1012 1138 1140
subst 1002 123 141 781 1004
subst 985 1112 1013 1141 1142
subst 985 1013 1010 1111 1143
subst 1011 983 1010 1144 1004
+ 1008 1017
* 20 150
+ 1147 150
+ 1148 1019
= 1149 0
+ 64 122
+ 0 1151
+ 1007 1152
+ 359 150
+ 8 1154
+ 1147 1155
= 1156 0
+ 1007 1151
+ 0 1158
+ 1147 1154
+ 8 1160
= 1161 11
+ 1147 945
+ 1147 0
+ 359 1164
= 1163 1165
* 122 148
+ 1167 11
+ 1167 0
+ 8 1169
= 1168 1170
all 1171
spec 37 1007 225
spec 1172 64 1173
spec 1166 122 1174
refl 1159
law 1176
subst 1162 1158 1009 1175 1177
+ 1147 11
+ 8 1164
= 1179 1180
spec 1172 0 1173
spec 1181 1151 1182
subst 1157 1159 1010 1178 1183
+ 122 1017
+ 1007 1185
+ 150 1019
+ 1147 1187
= 1188 1164
= 1187 0
+ 122 64
+ 0 1191
+ 150 359
+ 8 1193
= 1194 11
spec 613 64 614
refl 1192
law 1197
subst 1195 1191 1151 1196 1198
spec 649 0 650
spec 735 64 1200
subst 1190 1192 1152 1199 1201
refl 1186
law 1203
subst 1189 1185 1152 1202 1204
+ 1148 0
+ 1147 190
= 1206 1207
+ 1167 8
+ 1209 0
= 1210 1168
all 1211
spec 26 1007 225
spec 1212 122 1213
spec 1208 1017 1214
subst 1150 1186 1153 1205 1215
subst 1150 1153 1010 1184 1216
+ 1008 935
+ 1148 952
= 1219 1206
= 952 0
= 952 59
subst 1222 9 1012 1138 957
subst 1221 1025 1017 1099 1223
refl 1218
law 1225
subst 1220 935 1017 1224 1226
= 981 966
= 980 0
= 980 1048
subst 1230 9 1012 1138 998
subst 1229 1026 1008 1077 1231
refl 963
law 1233
subst 1228 503 1008 1232 1234
subst 982 1218 1146 1227 1235
subst 982 1146 1010 1217 1236
subst 982 1010 983 1145 1237
subst 982 983 964 1006 1238
mp 965 979 1239
mp 936 962 1240
mp 910 225 1241
intro 1242
gen 1243
mp 126 225 1244
intro 1245
dne 1246
intro 1247
intro 1248
gen 1249
gen 1250
gen 1251
mp 135 934 1252
intro 1253
+ 8 103
= 1255 1
= 103 1
imp 1256 1257
imp 119 1258
all 1259
= 2 1
= 1 1
imp 1261 1262
ind 119
refl 1
law 1265
intro 1266
mp 1263 1264 1267
= 12 1
nz 11
law 1270
s 21
= 1272 0
+ 20 9
= 0 1274
addS 8 0
law 1276
refl 1255
law 1278
subst 1275 1255 12 1277 1279
subst 1273 1255 1 225 1280
mp 1269 1271 1281
intro 1282
dne 1283
intro 1284
intro 1285
gen 1286
mp 1260 1268 1287
gen 1288
mp 121 1254 1289
intro 1290
= 93 8
imp 1292 83
all 1293
imp 1294 83
imp 1295 83
= 11 92
imp 1297 83
all 1298
imp 1299 83
imp 1296 1300
all 1301
imp 116 1302
all 1303
imp 86 83
imp 118 83
all 1306
imp 1307 83
imp 1305 1308
all 1309
ind 116
spec 86 0 225
mp 86 225 1312
intro 1313
dne 1314
intro 1315
gen 1316
mp 1310 1311 1317
= 28 970
imp 1319 83
all 1320
imp 1321 83
s 150
= 11 1323
imp 1324 83
all 1325
imp 1326 83
= 11 122
imp 1328 83
all 1329
imp 1330 83
spec 99 0 225
spec 98 20 1332
= 123 8
imp 1334 83
all 1335
imp 1336 83
imp 1337 83
spec 894 0 225
+ 970 0
= 1340 20
imp 1341 83
all 1342
imp 1343 83
+ 1323 0
= 1345 8
imp 1346 83
all 1347
imp 1348 83
= 1345 9
imp 1350 83
all 1351
imp 1352 83
imp 888 1353
spec 99 20 225
spec 1354 0 1355
mp 1337 1356 225
subst 1349 103 8 514 1357
mp 1344 225 1358
intro 1359
mp 1338 1339 1360
mp 1331 1333 1361
subst 1327 103 8 514 1362
mp 1322 225 1363
intro 1364
gen 1365
mp 106 487 1366
intro 1367
dne 1368
mp 1300 225 1369
intro 1370
= 11 970
imp 1372 83
all 1373
imp 1374 83
spec 86 9 225
subst 1375 1 0 338 1376
mp 1300 225 1377
intro 1378
mp 102 1371 1379
intro 1380
dne 1381
intro 1382
gen 1383
intro 1384
gen 1385
mp 1304 1318 1386
mp 117 1291 1387
intro 1388
imp 1257 83
= 9 103
imp 1391 83
all 1392
imp 1393 83
imp 1390 1394
imp 108 1395
all 1396
imp 1262 83
= 1 103
imp 1399 83
all 1400
imp 1401 83
imp 1398 1402
ind 108
mp 1262 225 1266
intro 1405
dne 1406
intro 1407
mp 1403 1404 1408
= 103 103
spec 1392 0 225
refl 103
law 1412
mp 1410 1411 1413
intro 1414
intro 1415
intro 1416
gen 1417
mp 1397 1409 1418
mp 109 1389 1419
intro 1420
= 1340 92
imp 1422 83
all 1423
imp 1424 83
spec 1423 0 225
+ 970 8
= 1427 103
= 0 600
refl 28
law 1430
subst 1429 28 8 225 1431
subst 401 8 28 1432 403
= 1427 0
+ 54 45
s 28
s 600
= 0 1437
= 1437 0
+ 45 54
+ 8 122
+ 1441 54
= 1442 0
+ 0 1014
+ 8 1063
+ 54 11
= 1445 1446
spec 37 0 225
spec 36 54 1448
spec 1447 20 1449
+ 0 1120
+ 122 54
+ 8 1452
= 1453 11
spec 699 54 700
refl 1451
law 1456
subst 1454 1120 1014 1455 1457
+ 1441 0
= 1459 731
spec 25 20 816
spec 1460 54 1461
subst 1443 1451 1444 1458 1462
subst 1443 1444 1435 1450 1463
s 45
= 0 1442
+ 45 1
s 1467
+ 1441 1
s 1469
= 1470 103
add0 45
law 1472
refl 1468
law 1474
subst 1471 1467 45 1473 1475
addS 45 1
law 1477
subst 1443 1468 1465 1476 1478
refl 1440
law 1480
subst 1466 1440 1465 1479 1481
= 1437 103
spec 699 0 700
refl 1436
law 1485
subst 1483 28 45 1484 1486
subst 1439 1465 1440 1482 1487
subst 1439 1440 1435 1464 1488
subst 1438 1436 1435 1489 1486
+ 1014 0
+ 54 122
+ 1492 8
= 1493 0
+ 54 28
+ 54 600
= 1496 1063
refl 1495
law 1498
subst 1497 28 45 1484 1499
+ 1492 0
+ 54 123
= 1501 1502
+ 1012 0
= 1504 1446
all 1505
spec 26 54 225
spec 1506 20 1507
spec 1503 0 1508
subst 1494 1495 1435 1500 1509
= 1427 16
= 970 0
= 0 1452
= 1452 0
s 341
= 1515 103
add0 20
law 1517
refl 1125
law 1519
subst 1516 458 20 1518 1520
addS 20 1
law 1522
subst 1514 1125 92 1521 1523
refl 1120
law 1525
subst 1513 1120 92 1524 1526
subst 1512 1120 1014 1455 1527
refl 93
law 1529
subst 1511 92 1014 1528 1530
subst 1434 1491 1435 1510 1531
subst 1434 1435 1436 1490 1532
subst 1428 28 8 1433 1533
mp 94 1426 1534
intro 1535
mp 1425 225 1536
intro 1537
gen 1538
mp 90 225 1539
intro 1540
dne 1541
intro 1542
gen 1543
gen 1544
mp 100 1421 1545
intro 1546
spec 84 0 225
mp 6 1548 453
intro 1549
gen 1550
mp 87 1547 1551
intro 1552
* 191 8
= 1554 0
* 0 21
* 8 191
= 1557 0
* 0 20
+ 1559 64
+ 1007 359
= 1561 0
+ 70 64
+ 1039 359
+ 1039 0
= 1564 1565
refl 1563
law 1567
subst 1566 64 59 362 1568
= 1561 1087
spec 65 20 361
refl 1560
law 1572
subst 1570 1559 70 1571 1573
subst 1562 1563 77 1569 1574
* 8 123
+ 1007 59
= 1576 1577
spec 73 20 1096
spec 1578 8 1579
subst 1558 1560 77 1575 1580
* 191 0
* 0 191
= 1582 1583
spec 66 21 225
spec 1584 0 1585
subst 1555 1556 77 1581 1586
gen 1587
gen 1588
gen 1589
mp 81 1553 1590
intro 1591
* 20 1255
+ 69 128
= 1593 1594
imp 72 1595
all 1596
* 8 2
* 8 1
+ 59 1599
= 1598 1600
ind 72
* 20 1123
= 1603 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1607 1608
* 20 1
= 0 1610
mul0 8
law 1612
refl 1599
law 1614
subst 1611 1599 1 1613 1615
refl 1606
law 1617
subst 1609 1 1599 1616 1618
= 0 1607
add0 59
law 1621
subst 1620 1606 59 1622 1618
subst 1605 1606 1600 1619 1623
= 1603 70
add0 0
law 1626
refl 1598
law 1628
subst 1625 2 0 1627 1629
subst 1604 59 1600 1624 1630
mp 1601 1602 1631
* 122 1274
= 1633 0
* 20 12
* 122 1272
= 1636 0
+ 68 20
* 122 21
+ 1639 122
= 1640 0
+ 71 20
+ 170 1039
+ 1643 122
= 1644 0
+ 70 20
+ 69 1646
+ 1039 122
+ 170 1648
+ 170 0
= 1649 1650
mulS 20 0
law 1652
subst 899 128 1646 1653 516
refl 1647
law 1655
subst 1651 1646 128 1654 1656
+ 1643 0
+ 170 1565
= 1658 1659
+ 187 8
+ 1661 0
+ 187 11
= 1662 1663
all 1664
spec 26 69 225
spec 1665 70 1666
spec 1660 20 1667
subst 1645 1647 1594 1657 1668
= 1640 141
refl 1638
law 1671
subst 1670 68 71 225 1672
subst 1641 1642 1594 1669 1673
mulS 20 11
law 1675
subst 1637 1638 1594 1674 1676
= 1633 369
refl 1593
law 1679
subst 1678 1255 12 1277 1680
subst 1634 1635 1594 1677 1681
intro 1682
gen 1683
mp 1597 1632 1684
gen 1685
gen 1686
mp 75 1592 1687
intro 1688
* 103 8
= 129 1690
imp 65 1691
all 1692
* 0 1
= 1694 51
ind 65
= 1599 0
* 1 8
= 0 1698
spec 52 0 225
refl 51
law 1701
subst 1699 51 1 1700 1702
mul0 0
law 1704
subst 1697 1 51 1703 1705
mp 1695 1696 1706
= 986 0
+ 59 8
+ 69 20
= 1710 0
+ 64 8
* 9 20
= 0 1713
spec 62 0 225
spec 61 8 1715
refl 1690
law 1717
subst 1714 1690 1712 1716 1718
= 1710 45
refl 1709
law 1721
subst 1720 59 64 225 1722
subst 1711 1712 1690 1719 1723
mulS 8 0
law 1725
subst 1708 1709 1690 1724 1726
intro 1727
gen 1728
mp 1693 1707 1729
gen 1730
mp 67 1689 1731
intro 1732
* 9 103
+ 129 103
= 1734 1735
imp 61 1736
all 1737
* 103 1
+ 1694 1
= 1739 1740
ind 61
* 9 1
= 1743 0
= 1 0
+ 1599 1
= 0 1746
add0 1694
law 1748
refl 1740
law 1750
subst 1747 1740 1694 1749 1751
= 0 1599
refl 1694
law 1754
subst 1753 1694 1 1705 1755
subst 1745 1694 1740 1752 1756
mul0 103
law 1758
subst 1744 1 1740 1757 1759
mp 1741 1742 1760
* 92 9
= 1762 0
+ 58 9
* 92 8
+ 1765 92
= 1766 0
+ 60 9
+ 69 8
+ 1769 92
= 1770 0
+ 60 8
s 1772
+ 1769 20
s 1774
= 1775 0
+ 1709 0
s 1777
+ 1710 8
s 1779
= 1780 0
+ 1709 103
+ 1710 9
+ 0 9
= 1783 1784
= 0 986
refl 129
law 1787
subst 1786 129 1709 1726 1788
refl 1782
law 1790
subst 1785 1709 129 1789 1791
= 0 1783
addS 1709 0
law 1794
subst 1793 1782 1778 1795 1791
subst 1781 1782 1735 1792 1796
= 1775 103
+ 1769 0
+ 1608 8
= 1799 1800
+ 170 8
+ 1802 0
+ 1650 8
= 1803 1804
all 1805
spec 32 59 225
spec 1806 0 1807
spec 1801 8 1808
refl 1773
law 1810
subst 1798 1772 1777 1809 1811
subst 1776 1778 1735 1797 1812
addS 60 8
law 1814
subst 1771 1773 1735 1813 1815
+ 0 92
= 1766 1817
refl 1764
law 1819
subst 1818 58 60 225 1820
subst 1767 1768 1735 1816 1821
mulS 9 0
law 1823
subst 1763 1764 1735 1822 1824
intro 1825
gen 1826
mp 1738 1761 1827
gen 1828
mp 63 1733 1829
intro 1830
= 1085 0
+ 1694 0
+ 1599 8
= 1834 0
= 1834 16
refl 1833
law 1837
subst 1836 1694 1 1705 1838
subst 1835 5 0 453 1839
mulS 0 1
law 1841
subst 1832 1833 0 1840 1842
gen 1843
mp 57 1831 1844
intro 1845
= 488 1
imp 52 1847
all 1848
* 1 1
= 1850 1
ind 52
mul0 1
law 1853
mp 1851 1852 1854
= 506 0
+ 51 1
+ 1698 1
= 1858 0
add0 51
law 1860
subst 1859 51 1 225 1861
mulS 1 0
law 1863
subst 1856 1857 1 1862 1864
intro 1865
gen 1866
mp 1849 1855 1867
mp 53 1846 1868
intro 1869
= 123 28
imp 1871 910
= 190 11
imp 1873 495
all 1874
spec 43 20 225
spec 1875 8 1876
spec 1872 0 1877
= 600 0
= 1441 0
spec 17 8 409
subst 1880 16 11 1881 225
subst 1879 45 11 1882 1484
mp 39 1878 1883
intro 1884
gen 1885
gen 1886
gen 1887
mp 50 1870 1888
intro 1889
+ 20 103
= 1891 1255
imp 1892 40
imp 41 1893
all 1894
= 1123 2
= 8 0
imp 1896 1897
ind 41
= 458 0
subst 1900 2 0 1627 225
= 0 458
refl 1123
law 1903
subst 1902 1123 8 1128 1904
subst 173 1123 0 1901 1905
intro 1906
mp 1898 1899 1907
= 1436 12
inj 28 11
law 1910
+ 122 9
= 1912 0
subst 1913 1255 12 1277 225
= 0 1912
addS 20 0
law 1916
refl 1891
law 1918
subst 1915 1891 1436 1917 1919
subst 1439 1891 12 1914 1920
mp 1909 1911 1921
mp 39 225 1922
intro 1923
intro 1924
gen 1925
mp 1895 1908 1926
gen 1927
gen 1928
mp 44 1890 1929
intro 1930
+ 122 21
= 1932 0
+ 191 8
= 1934 0
+ 140 0
+ 563 0
+ 20 123
= 1937 1938
spec 604 20 605
spec 1939 0 1940
= 1934 16
refl 22
law 1943
subst 1942 21 140 701 1944
subst 1935 1936 34 1941 1945
= 0 1934
+ 191 0
+ 122 28
= 1948 1949
spec 772 8 773
spec 1950 0 1951
subst 1947 22 23 1952 1944
subst 1933 22 34 1946 1953
gen 1954
gen 1955
gen 1956
mp 38 1931 1957
intro 1958
+ 20 16
+ 600 20
= 0 1961
spec 772 0 773
spec 603 8 1963
refl 29
law 1965
subst 1962 29 1960 1964 1966
= 1932 123
spec 1117 0 1118
refl 23
law 1970
subst 1968 11 16 1969 1971
subst 1933 1960 29 1967 1972
subst 1935 23 29 1973 1952
gen 1974
gen 1975
gen 1976
mp 33 1959 1977
intro 1978
+ 21 103
+ 20 1255
= 1980 1981
imp 24 1982
all 1983
+ 11 1
+ 8 2
= 1985 1986
ind 24
+ 21 1
= 1989 0
= 21 28
= 0 1123
refl 2
law 1993
subst 1992 2 0 1627 1994
refl 11
law 1996
subst 1991 0 2 1995 1997
add0 11
law 1999
subst 1990 11 1986 1998 2000
mp 1987 1988 2001
+ 191 9
= 2003 0
s 22
s 1934
= 2006 0
s 23
s 1932
= 2009 0
+ 20 12
+ 122 1272
= 2012 123
refl 2011
law 2014
subst 2013 12 1255 1280 2015
= 0 2012
addS 20 11
law 2018
subst 2017 2011 2008 2019 2015
subst 2010 2011 1981 2016 2020
= 2006 103
refl 2005
law 2023
subst 2022 22 23 225 2024
subst 2007 2008 1981 2021 2025
addS 21 0
law 2027
subst 2004 2005 1981 2026 2028
intro 2029
gen 2030
mp 1984 2002 2031
gen 2032
gen 2033
mp 27 1979 2034
intro 2035
+ 103 8
= 1255 2037
imp 17 2038
all 2039
= 2 5
ind 17
= 1123 0
+ 1 8
= 0 2044
refl 5
law 2046
subst 2045 5 0 453 2047
subst 2043 0 5 2048 1627
mp 2041 2042 2049
= 1274 0
s 16
+ 9 20
= 0 2053
spec 14 0 225
spec 13 8 2055
refl 2037
law 2057
subst 2054 2037 2052 2056 2058
= 1272 103
refl 12
law 2061
subst 2060 11 16 225 2062
subst 1273 2052 2037 2059 2063
subst 2051 12 2037 2064 1277
intro 2065
gen 2066
mp 2040 2050 2067
gen 2068
mp 19 2036 2069
intro 2070
+ 9 103
s 1255
= 2072 2073
imp 13 2074
all 2075
+ 103 1
s 2
= 2077 2078
ind 13
+ 9 1
= 2081 0
subst 1391 0 2 1995 1413
add0 103
law 2084
subst 2082 103 2078 2083 2085
mp 2079 2080 2086
+ 92 9
= 2088 0
s 10
+ 92 8
s 2091
= 2092 0
s 12
s 1272
= 2095 103
refl 2094
law 2097
subst 2096 12 1255 1280 2098
= 2092 103
refl 2090
law 2101
subst 2100 10 12 225 2102
subst 2093 2094 2073 2099 2103
addS 9 0
law 2105
subst 2089 2090 2073 2104 2106
intro 2107
gen 2108
mp 2076 2087 2109
gen 2110
mp 15 2071 2111
intro 2112
+ 1 103
= 2114 103
imp 6 2115
all 2116
+ 1 1
= 2118 1
ind 6
add0 1
law 2121
mp 2119 2120 2122
+ 1 9
= 2124 0
s 5
s 2044
= 2127 103
refl 2126
law 2129
subst 2128 5 0 225 2130
addS 1 0
law 2132
subst 2125 2126 103 2131 2133
intro 2134
gen 2135
mp 2117 2123 2136
mp 7 2113 2137
intro 2138
gen 1627
mp 4 2139 2140"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 3
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 3 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n0 + n3) = (n1 + n2)) → (((n0 + n5) = (n1 + n4)) → (((n2 = n4) → ((n3 = n5) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n0 + n3) = (n1 + n2)) → (((n0 + n5) = (n1 + n4)) → ((n2 = n4) ∧ (n3 = n5)))))))))))) :=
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
