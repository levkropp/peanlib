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
+ 0 6
+ 1 5
= 9 10
= 0 5
= 1 6
bot
imp 13 14
imp 12 15
imp 16 14
imp 11 17
imp 8 18
imp 4 19
all 20
all 21
all 22
all 23"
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
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 5 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 28 8
imp 97 92
all 98
imp 99 92
s 20
+ 101 0
= 102 9
imp 103 92
all 104
imp 105 92
imp 100 106
all 107
all 108
= 0 1
imp 110 92
s 0
= 8 112
imp 113 92
all 114
imp 115 92
imp 111 116
all 117
imp 100 92
= 11 20
imp 120 92
all 121
imp 122 92
imp 119 123
all 124
all 125
= 11 1
imp 127 110
all 128
all 129
v n3
+ 131 0
= 132 20
imp 133 92
all 134
imp 135 92
* 20 112
* 8 112
= 137 138
imp 139 40
imp 136 140
all 141
all 142
all 143
all 140
all 145
all 146
= 62 1
= 8 1
imp 111 149
imp 148 150
all 151
all 152
= 131 1
imp 154 92
= 131 8
= 20 0
imp 157 92
imp 156 158
imp 159 92
hyp
imp 149 92
= 20 1
v n4
= 164 0
+ 164 8
= 166 0
= 45 20
= 0 131
refl 20
law 170
subst 169 20 1 161 171
spec 6 8 161
subst 168 1 20 172 173
subst 167 21 8 174 161
+ 164 0
= 164 176
= 0 8
refl 0
law 179
subst 178 0 1 161 180
+ 164 1
= 0 182
+ 131 1
spec 3 131 161
refl 184
law 186
subst 183 184 131 185 187
subst 177 1 0 181 188
subst 165 132 8 175 189
mp 156 161 190
= 131 0
subst 192 1 0 181 161
mp 157 191 193
intro 194
intro 195
= 67 1
spec 152 0 161
spec 151 8 198
mp 197 199 161
mp 162 200 161
intro 201
* 8 20
= 203 0
spec 69 0 161
spec 68 8 205
subst 204 62 1 161 206
mp 197 202 207
mp 110 196 208
intro 209
* 20 131
= 211 1
* 131 0
= 213 1
imp 111 154
imp 214 215
spec 152 20 161
spec 216 131 217
mp 212 218 161
mp 155 219 161
intro 220
* 131 164
= 222 0
* 131 20
* 0 131
= 213 225
spec 69 20 161
spec 226 131 227
subst 223 224 1 161 228
mp 212 221 229
mp 163 210 230
mp 160 161 231
intro 232
+ 0 131
= 234 1
spec 129 0 161
spec 128 131 236
mp 235 237 161
mp 154 161 238
intro 239
dne 240
intro 241
+ 8 164
= 243 0
= 45 1
= 5 1
= 0 20
refl 8
law 248
subst 247 8 1 161 249
spec 3 1 161
subst 246 1 8 250 251
subst 245 1 20 172 252
subst 167 21 1 253 161
spec 18 0 161
spec 17 131 255
subst 244 132 1 254 256
mp 235 242 257
intro 258
mp 163 259 230
mp 160 161 260
intro 261
mp 162 233 262
intro 263
dne 264
mp 160 161 265
intro 266
= 21 1
= 132 1
imp 269 110
spec 129 20 161
spec 270 8 271
mp 268 272 161
mp 149 161 273
intro 274
dne 275
intro 276
+ 131 20
= 278 0
= 16 1
= 0 164
refl 131
law 282
subst 281 131 1 161 283
subst 246 1 0 181 251
subst 280 1 131 284 285
= 0 166
refl 132
law 288
subst 287 132 21 161 289
subst 279 132 1 286 290
mp 268 277 291
intro 292
mp 110 293 208
mp 160 161 294
intro 295
subst 165 1 8 250 161
mp 156 161 297
= 16 8
spec 6 0 161
subst 299 1 131 284 300
subst 279 132 0 301 290
= 131 132
= 0 184
+ 20 1
spec 3 20 161
refl 305
law 307
subst 304 305 20 306 308
subst 303 1 8 250 309
subst 192 21 0 302 310
mp 157 298 311
intro 312
mp 160 161 313
intro 314
mp 162 296 315
intro 316
dne 317
mp 160 161 318
intro 319
mp 155 267 320
intro 321
dne 322
intro 323
intro 324
intro 325
gen 326
gen 327
gen 328
gen 329
intro 330
spec 117 0 161
mp 111 332 161
* 1 112
= 137 334
* 131 112
= 336 334
imp 337 154
* 164 112
= 339 138
= 164 8
imp 340 341
all 342
spec 146 20 161
spec 343 1 344
spec 338 0 345
mp 335 346 161
intro 347
* 131 9
= 349 0
= 224 0
* 1 9
= 0 352
spec 52 112 161
refl 334
law 355
subst 353 334 1 354 356
subst 351 1 334 357 161
= 349 213
subst 247 8 112 161 249
refl 137
law 361
subst 359 112 8 360 362
subst 350 72 334 358 363
mp 335 348 364
mp 163 161 365
intro 366
gen 367
mp 115 333 368
intro 369
dne 370
intro 371
intro 372
gen 373
gen 374
mp 153 331 375
intro 376
imp 136 92
= 138 137
= 28 131
imp 380 92
all 381
imp 382 92
= 132 164
imp 384 92
all 385
imp 386 92
= 137 336
= 20 131
imp 388 389
imp 387 390
= 176 20
imp 392 92
all 393
imp 394 92
= 336 138
imp 396 156
imp 395 397
all 398
spec 143 8 161
spec 399 20 400
spec 391 0 401
= 176 8
imp 403 92
all 404
imp 405 92
imp 406 92
= 11 164
imp 408 92
all 409
imp 410 92
imp 407 411
spec 125 20 161
spec 412 8 413
mp 378 414 161
mp 383 402 415
= 0 349
subst 417 137 138 161 362
mp 379 416 418
subst 247 8 20 419 249
mp 40 161 420
intro 421
= 176 131
imp 423 92
all 424
imp 425 92
= 336 137
= 131 20
imp 427 428
imp 426 429
v n5
+ 431 0
= 432 20
imp 433 92
all 434
imp 435 92
imp 436 342
all 437
spec 143 20 161
spec 438 8 439
spec 430 0 440
mp 136 441 161
mp 139 442 161
mp 40 161 443
intro 444
mp 378 422 445
intro 446
dne 447
intro 448
gen 449
gen 450
gen 451
mp 147 377 452
intro 453
* 0 9
= 455 1
add0 131
law 457
subst 183 184 131 458 187
subst 177 1 0 181 459
subst 165 132 20 161 460
intro 461
+ 67 0
= 463 1
+ 203 0
= 465 1
imp 466 110
spec 129 67 161
spec 467 0 468
+ 203 8
= 470 0
* 8 101
= 0 472
mulS 0 8
law 474
refl 455
law 476
subst 473 455 463 475 477
subst 471 455 1 161 478
mp 464 469 479
mp 110 462 480
intro 481
+ 349 455
+ 349 1
= 483 484
+ 0 472
= 486 2
= 472 1
imp 487 488
s 131
* 20 490
+ 0 491
= 492 16
= 491 8
imp 493 494
all 495
spec 49 455 161
spec 496 1 497
spec 489 349 498
* 164 101
+ 500 472
= 501 0
* 132 9
* 166 101
= 504 0
* 20 9
* 131 101
= 507 0
+ 500 1
= 0 509
add0 349
law 511
refl 484
law 513
subst 510 484 349 512 514
= 0 500
refl 349
law 517
subst 516 349 506 161 518
subst 508 349 484 515 519
* 0 101
= 504 521
refl 503
law 523
subst 522 132 20 161 524
subst 505 506 484 520 525
* 8 131
+ 527 131
+ 67 528
+ 0 529
= 0 504
+ 54 8
* 234 532
+ 54 20
* 243 534
= 535 0
+ 0 67
+ 537 528
+ 8 203
+ 539 0
+ 8 465
= 540 541
spec 26 0 161
spec 25 67 543
spec 542 528 544
* 0 532
* 131 532
+ 546 547
* 8 534
* 164 534
+ 549 550
= 551 0
+ 537 547
+ 539 550
= 554 540
= 550 0
+ 131 527
+ 0 164
= 176 558
spec 18 131 161
spec 559 527 560
* 131 54
* 131 8
+ 562 563
* 164 54
* 164 20
+ 565 566
= 567 0
+ 131 563
+ 164 566
= 570 176
* 164 0
* 0 164
= 572 573
spec 69 131 161
spec 574 8 575
refl 569
law 577
subst 571 563 527 576 578
+ 0 566
= 567 580
spec 56 131 161
refl 564
law 583
subst 581 562 131 582 584
subst 568 569 557 579 585
+ 54 0
* 164 587
+ 565 572
= 588 589
* 431 11
* 431 8
* 431 0
+ 592 593
= 591 594
all 595
spec 77 131 161
spec 596 54 597
spec 590 8 598
subst 556 564 557 586 599
subst 556 557 528 561 600
refl 553
law 602
subst 555 547 528 601 603
+ 0 550
= 551 605
= 549 0
+ 55 67
* 8 54
+ 609 203
+ 0 203
= 610 611
spec 56 0 161
refl 608
law 614
subst 612 55 0 613 615
* 8 587
+ 609 62
= 617 618
spec 77 0 161
spec 76 54 620
spec 619 8 621
subst 607 608 537 616 622
refl 548
law 624
subst 606 546 537 623 625
subst 552 553 538 604 626
* 243 0
+ 62 572
= 628 629
spec 83 0 161
spec 82 131 631
spec 630 532 632
subst 536 548 538 627 633
subst 536 538 530 545 634
* 234 9
* 243 101
= 637 628
= 101 0
+ 8 54
= 28 45
spec 18 8 161
spec 641 54 642
+ 20 54
= 0 644
= 644 0
+ 8 1
s 647
s 305
= 649 112
add0 8
law 651
refl 648
law 653
subst 650 647 8 652 654
addS 8 1
law 656
subst 646 648 9 655 657
refl 640
law 659
subst 645 640 9 658 660
subst 639 640 532 643 661
refl 636
law 663
subst 638 9 532 662 664
spec 559 0 560
subst 522 132 234 666 524
subst 505 636 533 665 667
subst 505 533 530 635 668
subst 531 503 530 669 524
+ 528 537
* 20 164
+ 672 164
+ 673 539
= 674 0
+ 67 131
+ 0 676
+ 527 677
+ 203 164
+ 8 679
+ 672 680
= 681 0
+ 527 676
+ 0 683
+ 672 679
+ 8 685
= 686 11
+ 672 465
+ 672 0
+ 203 689
= 688 690
* 131 431
+ 692 11
+ 692 0
+ 8 694
= 693 695
all 696
spec 37 527 161
spec 697 67 698
spec 691 131 699
refl 684
law 701
subst 687 683 529 700 702
+ 672 11
+ 8 689
= 704 705
spec 697 0 698
spec 706 676 707
subst 682 684 530 703 708
+ 131 537
+ 527 710
+ 164 539
+ 672 712
= 713 689
= 712 0
+ 131 67
+ 0 716
+ 164 203
+ 8 718
= 719 11
spec 559 67 560
refl 717
law 722
subst 720 716 676 721 723
+ 164 11
+ 8 176
= 725 726
+ 431 11
+ 8 432
= 728 729
all 730
spec 37 131 161
spec 731 0 732
spec 727 67 733
subst 715 717 677 724 734
refl 711
law 736
subst 714 710 677 735 737
+ 673 0
+ 672 176
= 739 740
+ 692 8
+ 742 0
= 743 693
all 744
spec 26 527 161
spec 745 131 746
spec 741 537 747
subst 675 711 678 738 748
subst 675 678 530 709 749
+ 528 455
+ 673 472
= 752 739
= 472 0
= 472 62
subst 755 9 532 662 477
subst 754 546 537 623 756
refl 751
law 758
subst 753 455 537 757 759
= 501 486
= 500 0
= 500 572
subst 763 9 532 662 518
subst 762 547 528 601 764
refl 483
law 766
subst 761 349 528 765 767
subst 502 751 671 760 768
subst 502 671 530 750 769
subst 502 530 503 670 770
subst 502 503 484 526 771
mp 485 499 772
mp 456 482 773
mp 428 161 774
intro 775
gen 776
mp 135 161 777
intro 778
dne 779
intro 780
intro 781
gen 782
gen 783
gen 784
mp 144 454 785
intro 786
+ 8 112
= 788 1
= 112 1
imp 789 790
imp 128 791
all 792
= 2 1
= 1 1
imp 794 795
ind 128
refl 1
law 798
intro 799
mp 796 797 800
= 12 1
nz 11
law 803
s 21
= 805 0
+ 20 9
= 0 807
addS 8 0
law 809
refl 788
law 811
subst 808 788 12 810 812
subst 806 788 1 161 813
mp 802 804 814
intro 815
dne 816
intro 817
intro 818
gen 819
mp 793 801 820
gen 821
mp 130 787 822
intro 823
= 102 8
imp 825 92
all 826
imp 827 92
imp 828 92
= 11 101
imp 830 92
all 831
imp 832 92
imp 829 833
all 834
imp 125 835
all 836
imp 95 92
imp 127 92
all 839
imp 840 92
imp 838 841
all 842
ind 125
spec 95 0 161
mp 95 161 845
intro 846
dne 847
intro 848
gen 849
mp 843 844 850
= 28 490
imp 852 92
all 853
imp 854 92
s 164
= 11 856
imp 857 92
all 858
imp 859 92
= 11 131
imp 861 92
all 862
imp 863 92
spec 108 0 161
spec 107 20 865
= 132 8
imp 867 92
all 868
imp 869 92
imp 870 92
spec 412 0 161
+ 490 0
= 873 20
imp 874 92
all 875
imp 876 92
+ 856 0
= 878 8
imp 879 92
all 880
imp 881 92
= 878 9
imp 883 92
all 884
imp 885 92
imp 406 886
spec 108 20 161
spec 887 0 888
mp 870 889 161
subst 882 112 8 360 890
mp 877 161 891
intro 892
mp 871 872 893
mp 864 866 894
subst 860 112 8 360 895
mp 855 161 896
intro 897
gen 898
mp 115 333 899
intro 900
dne 901
mp 833 161 902
intro 903
= 11 490
imp 905 92
all 906
imp 907 92
spec 95 9 161
subst 908 1 0 181 909
mp 833 161 910
intro 911
mp 111 904 912
intro 913
dne 914
intro 915
gen 916
intro 917
gen 918
mp 837 851 919
mp 126 824 920
intro 921
imp 790 92
= 9 112
imp 924 92
all 925
imp 926 92
imp 923 927
imp 117 928
all 929
imp 795 92
= 1 112
imp 932 92
all 933
imp 934 92
imp 931 935
ind 117
mp 795 161 799
intro 938
dne 939
intro 940
mp 936 937 941
= 112 112
spec 925 0 161
refl 112
law 945
mp 943 944 946
intro 947
intro 948
intro 949
gen 950
mp 930 942 951
mp 118 922 952
intro 953
= 873 101
imp 955 92
all 956
imp 957 92
spec 956 0 161
+ 490 8
= 960 112
+ 131 8
= 0 962
refl 28
law 964
subst 963 28 8 161 965
subst 247 8 28 966 249
= 960 0
+ 54 45
s 28
s 962
= 0 971
= 971 0
+ 45 54
+ 8 131
+ 975 54
= 976 0
+ 0 534
+ 8 587
+ 54 11
= 979 980
spec 37 0 161
spec 36 54 982
spec 981 20 983
+ 0 644
+ 131 54
+ 8 986
= 987 11
= 132 234
spec 18 20 161
spec 989 54 990
refl 985
law 992
subst 988 644 534 991 993
+ 975 0
+ 8 132
= 995 996
spec 25 20 543
spec 997 54 998
subst 977 985 978 994 999
subst 977 978 969 984 1000
s 45
= 0 976
+ 45 1
s 1004
+ 975 1
s 1006
= 1007 112
add0 45
law 1009
refl 1005
law 1011
subst 1008 1004 45 1010 1012
addS 45 1
law 1014
subst 977 1005 1002 1013 1015
refl 974
law 1017
subst 1003 974 1002 1016 1018
= 971 112
spec 989 0 990
refl 970
law 1022
subst 1020 28 45 1021 1023
subst 973 1002 974 1019 1024
subst 973 974 969 1001 1025
subst 972 970 969 1026 1023
+ 534 0
+ 54 131
+ 1029 8
= 1030 0
+ 54 28
+ 54 962
= 1033 587
refl 1032
law 1035
subst 1034 28 45 1021 1036
+ 1029 0
+ 54 132
= 1038 1039
+ 532 0
= 1041 980
all 1042
spec 26 54 161
spec 1043 20 1044
spec 1040 0 1045
subst 1031 1032 969 1037 1046
= 960 16
= 490 0
= 0 986
= 986 0
s 184
= 1052 112
add0 20
law 1054
refl 649
law 1056
subst 1053 305 20 1055 1057
addS 20 1
law 1059
subst 1051 649 101 1058 1060
refl 644
law 1062
subst 1050 644 101 1061 1063
subst 1049 644 534 991 1064
refl 102
law 1066
subst 1048 101 534 1065 1067
subst 968 1028 969 1047 1068
subst 968 969 970 1027 1069
subst 961 28 8 967 1070
mp 103 959 1071
intro 1072
mp 958 161 1073
intro 1074
gen 1075
mp 99 161 1076
intro 1077
dne 1078
intro 1079
gen 1080
gen 1081
mp 109 954 1082
intro 1083
spec 93 0 161
mp 6 1085 300
intro 1086
gen 1087
mp 96 1084 1088
intro 1089
* 72 112
* 20 138
= 1091 1092
imp 87 1093
all 1094
* 62 1
* 0 1
* 8 1097
= 1096 1098
ind 87
* 72 1
= 1101 0
= 1 0
* 8 1
* 20 1
= 1105 73
= 0 1104
mul0 0
law 1108
refl 1097
law 1110
subst 1107 1097 1 1109 1111
refl 1104
law 1113
subst 1106 1 1097 1112 1114
= 0 1105
mul0 8
law 1117
subst 1116 1104 1 1118 1114
subst 1103 1104 1098 1115 1119
mul0 62
law 1121
subst 1102 1 1098 1120 1122
mp 1099 1100 1123
* 224 9
= 1125 0
+ 85 72
* 224 8
+ 1128 224
= 1129 0
+ 86 72
* 131 72
+ 1132 224
= 1133 0
+ 62 8
* 20 1135
+ 72 20
* 131 1137
= 1138 213
= 0 506
mulS 8 0
law 1141
refl 138
law 1143
subst 1140 138 1135 1142 1144
refl 1136
law 1146
subst 1139 1135 138 1145 1147
= 0 1138
+ 72 0
* 131 1150
+ 1132 213
= 1151 1152
* 164 11
* 164 8
+ 1155 572
= 1154 1156
all 1157
spec 77 20 161
spec 1158 62 1159
spec 1153 8 1160
subst 1149 1136 1131 1161 1147
subst 1134 1136 1092 1148 1162
+ 0 224
= 1129 1164
refl 1127
law 1166
subst 1165 85 86 161 1167
subst 1130 1131 1092 1163 1168
mulS 72 0
law 1170
subst 1126 1127 1092 1169 1171
intro 1172
gen 1173
mp 1095 1124 1174
gen 1175
gen 1176
mp 90 1090 1177
intro 1178
* 278 8
= 1180 0
* 0 21
* 8 278
= 1183 0
* 0 20
+ 1185 67
+ 527 203
= 1187 0
+ 73 67
+ 563 203
+ 563 0
= 1190 1191
refl 1189
law 1193
subst 1192 67 62 206 1194
= 1187 611
spec 68 20 205
refl 1186
law 1198
subst 1196 1185 73 1197 1199
subst 1188 1189 80 1195 1200
* 8 132
+ 527 62
= 1202 1203
spec 76 20 620
spec 1204 8 1205
subst 1184 1186 80 1201 1206
* 278 0
* 0 278
= 1208 1209
spec 69 21 161
spec 1210 0 1211
subst 1181 1182 80 1207 1212
gen 1213
gen 1214
gen 1215
mp 84 1179 1216
intro 1217
* 20 788
+ 72 137
= 1219 1220
imp 75 1221
all 1222
* 8 2
+ 62 1104
= 1224 1225
ind 75
* 20 647
= 1228 0
= 72 0
+ 62 1
+ 72 1
= 1232 1150
refl 1231
law 1234
subst 1233 1 1104 1119 1235
= 0 1232
add0 62
law 1238
subst 1237 1231 62 1239 1235
subst 1230 1231 1225 1236 1240
= 1228 73
add0 0
law 1243
refl 1224
law 1245
subst 1242 2 0 1244 1246
subst 1229 62 1225 1241 1247
mp 1226 1227 1248
* 131 807
= 1250 0
* 20 12
* 131 805
= 1253 0
+ 71 20
* 131 21
+ 1256 131
= 1257 0
+ 74 20
+ 224 563
+ 1260 131
= 1261 0
+ 73 20
+ 72 1263
+ 563 131
+ 224 1265
+ 224 0
= 1266 1267
mulS 20 0
law 1269
subst 417 137 1263 1270 362
refl 1264
law 1272
subst 1268 1263 137 1271 1273
+ 1260 0
+ 224 1191
= 1275 1276
* 164 131
+ 1278 8
+ 1279 0
+ 1278 11
= 1280 1281
all 1282
spec 26 72 161
spec 1283 73 1284
spec 1277 20 1285
subst 1262 1264 1220 1274 1286
= 1257 234
refl 1255
law 1289
subst 1288 71 74 161 1290
subst 1258 1259 1220 1287 1291
mulS 20 11
law 1293
subst 1254 1255 1220 1292 1294
= 1250 213
refl 1219
law 1297
subst 1296 788 12 810 1298
subst 1251 1252 1220 1295 1299
intro 1300
gen 1301
mp 1223 1249 1302
gen 1303
gen 1304
mp 78 1218 1305
intro 1306
* 112 8
= 138 1308
imp 68 1309
all 1310
= 1097 51
ind 68
= 1104 0
* 1 8
= 0 1315
spec 52 0 161
refl 51
law 1318
subst 1316 51 1 1317 1319
subst 1314 1 51 1320 1109
mp 1312 1313 1321
= 506 0
= 1137 0
+ 67 8
* 9 20
= 0 1326
spec 65 0 161
spec 64 8 1328
refl 1308
law 1330
subst 1327 1308 1325 1329 1331
= 1137 45
refl 1135
law 1334
subst 1333 62 67 161 1335
subst 1324 1325 1308 1332 1336
subst 1323 1135 1308 1337 1142
intro 1338
gen 1339
mp 1311 1322 1340
gen 1341
mp 70 1307 1342
intro 1343
* 9 112
+ 138 112
= 1345 1346
imp 64 1347
all 1348
* 112 1
+ 1097 1
= 1350 1351
ind 64
* 9 1
= 1354 0
+ 1104 1
= 0 1356
add0 1097
law 1358
refl 1351
law 1360
subst 1357 1351 1097 1359 1361
subst 1103 1097 1351 1362 1112
mul0 112
law 1364
subst 1355 1 1351 1363 1365
mp 1352 1353 1366
* 101 9
= 1368 0
+ 61 9
* 101 8
+ 1371 101
= 1372 0
+ 63 9
+ 72 8
+ 1375 101
= 1376 0
+ 63 8
s 1378
+ 1375 20
s 1380
= 1381 0
+ 1135 0
s 1383
+ 1137 8
s 1385
= 1386 0
+ 1135 112
+ 1137 9
+ 0 9
= 1389 1390
refl 1388
law 1392
subst 1391 1135 138 1145 1393
= 0 1389
addS 1135 0
law 1396
subst 1395 1388 1384 1397 1393
subst 1387 1388 1346 1394 1398
= 1381 112
+ 1375 0
+ 1150 8
= 1401 1402
+ 224 8
+ 1404 0
+ 1267 8
= 1405 1406
all 1407
spec 32 62 161
spec 1408 0 1409
spec 1403 8 1410
refl 1379
law 1412
subst 1400 1378 1383 1411 1413
subst 1382 1384 1346 1399 1414
addS 63 8
law 1416
subst 1377 1379 1346 1415 1417
+ 0 101
= 1372 1419
refl 1370
law 1421
subst 1420 61 63 161 1422
subst 1373 1374 1346 1418 1423
mulS 9 0
law 1425
subst 1369 1370 1346 1424 1426
intro 1427
gen 1428
mp 1349 1367 1429
gen 1430
mp 66 1344 1431
intro 1432
* 54 112
= 1434 112
imp 59 1435
all 1436
* 54 1
= 1438 1
ind 59
mul0 54
law 1441
mp 1439 1440 1442
* 54 9
= 1444 0
+ 58 54
* 54 8
+ 1447 54
= 1448 0
+ 58 1
s 1450
+ 1447 1
s 1452
= 1453 0
s 58
s 1447
= 1456 112
refl 1455
law 1458
subst 1457 58 0 161 1459
= 1453 112
add0 58
law 1462
refl 1451
law 1464
subst 1461 1450 58 1463 1465
subst 1454 1455 112 1460 1466
addS 58 1
law 1468
subst 1449 1451 112 1467 1469
mulS 54 0
law 1471
subst 1445 1446 112 1470 1472
intro 1473
gen 1474
mp 1437 1443 1475
mp 60 1433 1476
intro 1477
= 609 0
+ 1097 0
+ 1104 8
= 1481 0
= 1481 16
refl 1480
law 1484
subst 1483 1097 1 1109 1485
subst 1482 5 0 300 1486
mulS 0 1
law 1488
subst 1479 1480 0 1487 1489
gen 1490
mp 57 1478 1491
intro 1492
= 334 1
imp 52 1494
all 1495
* 1 1
= 1497 1
ind 52
mul0 1
law 1500
mp 1498 1499 1501
= 352 0
+ 51 1
+ 1315 1
= 1505 0
add0 51
law 1507
subst 1506 51 1 161 1508
mulS 1 0
law 1510
subst 1503 1504 1 1509 1511
intro 1512
gen 1513
mp 1496 1502 1514
mp 53 1493 1515
intro 1516
= 132 28
imp 1518 428
= 176 11
imp 1520 341
all 1521
spec 43 20 161
spec 1522 8 1523
spec 1519 0 1524
= 962 0
= 975 0
spec 17 8 255
subst 1527 16 11 1528 161
subst 1526 45 11 1529 1021
mp 39 1525 1530
intro 1531
gen 1532
gen 1533
gen 1534
mp 50 1517 1535
intro 1536
+ 20 112
= 1538 788
imp 1539 40
imp 41 1540
all 1541
= 647 2
= 8 0
imp 1543 1544
ind 41
= 305 0
subst 1547 2 0 1244 161
= 0 305
refl 647
law 1550
subst 1549 647 8 652 1551
subst 157 647 0 1548 1552
intro 1553
mp 1545 1546 1554
= 970 12
inj 28 11
law 1557
+ 131 9
= 1559 0
subst 1560 788 12 810 161
= 0 1559
addS 20 0
law 1563
refl 1538
law 1565
subst 1562 1538 970 1564 1566
subst 973 1538 12 1561 1567
mp 1556 1558 1568
mp 39 161 1569
intro 1570
intro 1571
gen 1572
mp 1542 1555 1573
gen 1574
gen 1575
mp 44 1537 1576
intro 1577
+ 131 21
= 1579 0
+ 278 8
= 1581 0
+ 8 20
+ 1583 0
+ 20 131
+ 1585 0
+ 20 132
= 1586 1587
+ 962 0
+ 131 11
= 1589 1590
all 1591
spec 26 8 161
spec 1592 20 1593
spec 1588 0 1594
= 1581 16
spec 989 8 990
refl 22
law 1598
subst 1596 21 1583 1597 1599
subst 1582 1584 34 1595 1600
= 0 1581
+ 278 0
+ 131 28
= 1603 1604
+ 166 0
= 1606 725
all 1607
spec 26 20 161
spec 1608 8 1609
spec 1605 0 1610
subst 1602 22 23 1611 1599
subst 1580 22 34 1601 1612
gen 1613
gen 1614
gen 1615
mp 38 1578 1616
intro 1617
+ 20 16
+ 962 20
= 0 1620
spec 1608 0 1609
spec 1591 8 1622
refl 29
law 1624
subst 1621 29 1619 1623 1625
= 1579 132
spec 641 0 642
refl 23
law 1629
subst 1627 11 16 1628 1630
subst 1580 1619 29 1626 1631
subst 1582 23 29 1632 1611
gen 1633
gen 1634
gen 1635
mp 33 1618 1636
intro 1637
+ 21 112
+ 20 788
= 1639 1640
imp 24 1641
all 1642
+ 11 1
+ 8 2
= 1644 1645
ind 24
+ 21 1
= 1648 0
= 21 28
= 0 647
refl 2
law 1652
subst 1651 2 0 1244 1653
refl 11
law 1655
subst 1650 0 2 1654 1656
add0 11
law 1658
subst 1649 11 1645 1657 1659
mp 1646 1647 1660
+ 278 9
= 1662 0
s 22
s 1581
= 1665 0
s 23
s 1579
= 1668 0
+ 20 12
+ 131 805
= 1671 132
refl 1670
law 1673
subst 1672 12 788 813 1674
= 0 1671
addS 20 11
law 1677
subst 1676 1670 1667 1678 1674
subst 1669 1670 1640 1675 1679
= 1665 112
refl 1664
law 1682
subst 1681 22 23 161 1683
subst 1666 1667 1640 1680 1684
addS 21 0
law 1686
subst 1663 1664 1640 1685 1687
intro 1688
gen 1689
mp 1643 1661 1690
gen 1691
gen 1692
mp 27 1638 1693
intro 1694
+ 112 8
= 788 1696
imp 17 1697
all 1698
= 2 5
ind 17
= 647 0
+ 1 8
= 0 1703
refl 5
law 1705
subst 1704 5 0 300 1706
subst 1702 0 5 1707 1244
mp 1700 1701 1708
= 807 0
s 16
+ 9 20
= 0 1712
spec 14 0 161
spec 13 8 1714
refl 1696
law 1716
subst 1713 1696 1711 1715 1717
= 805 112
refl 12
law 1720
subst 1719 11 16 161 1721
subst 806 1711 1696 1718 1722
subst 1710 12 1696 1723 810
intro 1724
gen 1725
mp 1699 1709 1726
gen 1727
mp 19 1695 1728
intro 1729
+ 9 112
s 788
= 1731 1732
imp 13 1733
all 1734
+ 112 1
s 2
= 1736 1737
ind 13
+ 9 1
= 1740 0
subst 924 0 2 1654 946
add0 112
law 1743
subst 1741 112 1737 1742 1744
mp 1738 1739 1745
+ 101 9
= 1747 0
s 10
+ 101 8
s 1750
= 1751 0
s 12
s 805
= 1754 112
refl 1753
law 1756
subst 1755 12 788 813 1757
= 1751 112
refl 1749
law 1760
subst 1759 10 12 161 1761
subst 1752 1753 1732 1758 1762
addS 9 0
law 1764
subst 1748 1749 1732 1763 1765
intro 1766
gen 1767
mp 1735 1746 1768
gen 1769
mp 15 1730 1770
intro 1771
+ 1 112
= 1773 112
imp 6 1774
all 1775
+ 1 1
= 1777 1
ind 6
add0 1
law 1780
mp 1778 1779 1781
+ 1 9
= 1783 0
s 5
s 1703
= 1786 112
refl 1785
law 1788
subst 1787 5 0 161 1789
addS 1 0
law 1791
subst 1784 1785 112 1790 1792
intro 1793
gen 1794
mp 1776 1782 1795
mp 7 1772 1796
intro 1797
gen 1244
mp 4 1798 1799"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n0 + n3) = (n1 + n2)) → (((n0 = n2) → ((n1 = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n0 + n3) = (n1 + n2)) → ((n0 = n2) ∧ (n1 = n3))))))))) :=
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
