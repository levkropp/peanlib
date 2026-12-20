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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 11
+ 12 3
= 13 5
imp 14 7
all 15
imp 16 7
s 5
+ 18 3
s 11
* 20 20
= 19 21
imp 22 7
all 23
imp 24 7
imp 25 7
imp 17 26
imp 27 7
+ 20 3
= 29 5
imp 30 7
all 31
imp 32 7
imp 28 33
imp 10 34
all 35
all 36"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 8 6
imp 90 80
all 91
imp 92 80
all 93
= 5 1
= 25 5
imp 96 80
all 97
imp 98 80
imp 95 99
all 100
all 101
v n3
+ 103 1
= 104 17
imp 105 80
all 106
imp 107 80
= 104 5
imp 109 80
all 110
imp 111 80
imp 99 112
imp 108 113
all 114
all 115
all 116
v n4
+ 118 1
= 119 103
imp 120 80
all 121
imp 122 80
+ 118 17
+ 124 1
+ 103 5
= 125 126
imp 127 80
all 128
imp 129 80
imp 99 130
imp 123 131
all 132
all 133
all 134
all 135
* 118 17
+ 137 1
* 103 5
= 138 139
imp 140 80
all 141
imp 142 80
imp 99 143
imp 123 144
all 145
all 146
all 147
all 148
s 17
+ 150 1
= 151 6
imp 152 80
all 153
imp 154 80
imp 99 155
all 156
all 157
= 7 5
imp 159 80
all 160
imp 161 80
imp 162 80
all 163
= 1 0
imp 165 80
s 1
= 5 167
imp 168 80
all 169
imp 170 80
imp 166 171
all 172
imp 99 80
= 8 17
imp 175 80
all 176
imp 177 80
imp 174 178
all 179
all 180
imp 95 80
= 151 5
imp 183 80
all 184
imp 185 80
imp 182 186
imp 99 187
all 188
all 189
= 7 17
imp 191 80
all 192
imp 193 80
imp 174 194
all 195
all 196
s 118
+ 198 1
= 199 103
imp 200 80
all 201
imp 202 80
+ 51 1
= 204 17
imp 205 80
all 206
imp 207 80
s 137
+ 209 1
= 210 139
imp 211 80
all 212
imp 213 80
imp 99 214
imp 208 215
imp 203 216
all 217
all 218
all 219
all 220
s 51
+ 222 1
= 223 5
imp 224 80
all 225
imp 226 80
* 5 5
= 7 228
imp 229 80
all 230
imp 231 80
imp 227 232
all 233
imp 112 80
= 7 103
imp 236 80
all 237
imp 238 80
imp 235 239
hyp
spec 196 5 241
spec 240 1 242
= 151 17
imp 244 80
all 245
imp 246 80
spec 163 5 241
* 17 17
+ 249 1
= 250 17
imp 251 80
all 252
imp 253 80
= 151 249
imp 255 80
all 256
imp 257 80
s 103
+ 259 1
* 103 103
= 260 261
imp 262 80
all 263
imp 264 80
+ 261 1
= 266 5
imp 267 80
all 268
imp 269 80
= 260 5
imp 271 80
all 272
imp 273 80
imp 270 274
imp 265 275
= 199 17
imp 277 80
all 278
imp 279 80
= 199 5
imp 281 80
all 282
imp 283 80
imp 99 284
imp 280 285
all 286
spec 116 6 241
spec 287 228 288
spec 276 5 289
= 223 17
imp 291 80
all 292
imp 293 80
spec 233 5 241
mp 294 295 241
mp 258 290 296
+ 228 1
= 298 17
imp 299 80
all 300
imp 301 80
= 250 228
imp 303 80
all 304
imp 305 80
= 266 249
imp 307 80
all 308
imp 309 80
= 250 5
imp 311 80
all 312
imp 313 80
imp 314 270
imp 310 315
* 118 118
+ 317 1
= 318 17
imp 319 80
all 320
imp 321 80
= 318 5
imp 323 80
all 324
imp 325 80
imp 99 326
imp 322 327
all 328
* 1 1
spec 116 228 241
spec 329 330 331
spec 316 5 332
= 266 66
imp 334 80
all 335
imp 336 80
imp 112 337
imp 108 338
v n5
+ 340 1
= 341 103
imp 342 80
all 343
imp 344 80
* 340 17
+ 346 1
= 347 139
imp 348 80
all 349
imp 350 80
imp 99 351
imp 345 352
all 353
all 354
spec 148 5 241
spec 355 1 356
spec 146 5 357
spec 339 1 358
mp 99 359 241
mp 99 360 241
mp 306 333 361
* 6 6
= 151 363
imp 364 80
all 365
imp 366 80
imp 367 80
imp 302 368
mp 302 241 241
intro 370
intro 371
mp 369 241 372
intro 373
dne 374
mp 302 362 375
mp 254 297 376
mp 247 248 377
intro 378
mp 174 243 379
intro 380
intro 381
gen 382
gen 383
intro 384
* 51 5
s 386
+ 387 1
= 388 228
imp 389 80
all 390
imp 391 80
= 7 387
imp 393 80
all 394
imp 395 80
* 51 17
s 397
= 151 398
imp 399 80
all 400
imp 401 80
+ 398 1
= 403 5
imp 404 80
all 405
imp 406 80
imp 407 186
imp 402 408
= 260 17
imp 410 80
all 411
imp 412 80
imp 99 274
imp 413 414
all 415
s 52
spec 116 167 241
spec 416 417 418
spec 409 330 419
= 167 417
= 6 1
imp 422 186
spec 101 167 241
spec 423 417 424
= 1 387
= 387 1
+ 1 51
spec 15 1 241
spec 14 51 429
+ 5 51
= 1 431
= 431 1
+ 1 0
s 434
+ 5 0
s 436
= 437 167
add0 1
law 439
refl 435
law 441
subst 438 434 1 440 442
addS 1 0
law 444
subst 433 435 167 443 445
refl 428
law 447
subst 432 428 167 446 448
= 387 167
spec 53 1 241
refl 417
law 452
subst 450 52 1 451 453
subst 427 167 428 449 454
subst 427 428 204 430 455
subst 426 417 204 456 453
subst 422 428 204 430 449
subst 422 204 417 457 458
mp 421 425 459
mp 396 420 460
= 298 228
imp 462 80
all 463
imp 464 80
= 403 249
imp 466 80
all 467
imp 468 80
imp 314 407
imp 469 470
* 51 103
s 472
+ 473 1
= 474 17
imp 475 80
all 476
imp 477 80
= 474 5
imp 479 80
all 480
imp 481 80
imp 99 482
imp 478 483
all 484
spec 116 417 241
spec 485 330 486
spec 471 330 487
= 204 5
imp 489 80
all 490
imp 491 80
= 403 66
imp 493 80
all 494
imp 495 80
imp 99 496
imp 208 497
imp 294 498
= 223 103
imp 500 80
all 501
imp 502 80
= 403 139
imp 504 80
all 505
imp 506 80
imp 99 507
imp 208 508
imp 503 509
all 510
all 511
spec 220 51 241
spec 512 1 513
spec 511 1 514
spec 499 1 515
mp 227 516 241
= 204 222
imp 518 80
all 519
imp 520 80
imp 227 492
imp 521 522
imp 99 492
imp 208 524
all 525
spec 116 51 241
spec 526 222 527
spec 523 1 528
spec 93 51 241
mp 521 529 530
mp 227 531 241
mp 492 517 532
spec 83 1 241
mp 83 533 534
mp 392 488 535
= 330 330
= 228 1
imp 538 314
spec 101 330 241
spec 539 330 540
refl 330
law 542
mp 537 541 543
mp 465 536 544
mp 392 461 545
intro 546
gen 547
mp 234 385 548
intro 549
* 198 17
+ 551 1
= 552 139
imp 553 80
all 554
imp 555 80
= 210 551
imp 557 80
all 558
imp 559 80
* 340 103
s 561
+ 562 1
s 340
* 564 103
= 563 565
imp 566 80
all 567
imp 568 80
+ 565 1
= 570 5
imp 571 80
all 572
imp 573 80
= 563 5
imp 575 80
all 576
imp 577 80
imp 574 578
imp 569 579
v n6
* 581 118
s 582
+ 583 1
= 584 17
imp 585 80
all 586
imp 587 80
= 584 5
imp 589 80
all 590
imp 591 80
imp 99 592
imp 588 593
all 594
* 259 5
s 139
spec 116 597 241
spec 595 596 598
spec 580 67 599
+ 137 51
+ 601 1
= 602 551
imp 603 80
all 604
imp 605 80
= 210 601
imp 607 80
all 608
imp 609 80
+ 561 51
= 563 611
imp 612 80
all 613
imp 614 80
+ 611 1
= 616 5
imp 617 80
all 618
imp 619 80
imp 620 578
imp 615 621
+ 139 51
spec 595 623 598
spec 622 596 624
= 597 623
= 209 1
imp 627 578
spec 101 597 241
spec 628 623 629
* 5 103
+ 51 631
= 1 601
= 601 1
+ 631 51
* 17 118
+ 636 1
+ 1 636
= 637 638
spec 15 631 241
spec 639 51 640
= 601 428
* 118 1
* 1 118
= 643 644
spec 63 103 241
spec 645 5 646
refl 623
law 648
subst 642 139 631 647 649
subst 634 635 632 641 650
subst 633 623 632 651 649
s 631
+ 636 51
= 1 654
= 654 1
+ 631 0
s 657
+ 636 0
s 659
= 660 167
add0 631
law 662
refl 658
law 664
subst 661 657 631 663 665
addS 631 0
law 667
subst 656 658 653 666 668
refl 635
law 670
subst 655 635 653 669 671
= 209 167
refl 597
law 674
subst 673 139 631 647 675
subst 627 653 635 672 676
subst 627 635 632 641 677
subst 627 632 623 652 678
mp 626 630 679
mp 610 625 680
+ 137 17
+ 682 1
= 683 551
imp 684 80
all 685
imp 686 80
= 602 682
imp 688 80
all 689
imp 690 80
+ 561 103
= 616 692
imp 693 80
all 694
imp 695 80
+ 692 1
= 697 5
imp 698 80
all 699
imp 700 80
imp 701 620
imp 696 702
+ 582 51
+ 704 1
= 705 17
imp 706 80
all 707
imp 708 80
= 705 5
imp 710 80
all 711
imp 712 80
imp 99 713
imp 709 714
all 715
+ 139 5
spec 116 623 241
spec 716 717 718
spec 703 596 719
= 138 137
imp 721 80
all 722
imp 723 80
+ 561 1
= 725 561
imp 726 80
all 727
imp 728 80
+ 561 5
= 616 730
imp 731 80
all 732
imp 733 80
imp 492 734
imp 729 735
+ 582 1
= 737 582
imp 738 80
all 739
imp 740 80
+ 582 17
+ 742 1
+ 582 5
= 743 744
imp 745 80
all 746
imp 747 80
imp 99 748
imp 741 749
all 750
v n7
* 752 340
+ 753 1
= 754 103
imp 755 80
all 756
imp 757 80
+ 753 17
+ 759 1
= 760 126
imp 761 80
all 762
imp 763 80
imp 99 764
imp 758 765
all 766
all 767
spec 135 139 241
spec 768 139 769
spec 751 51 770
spec 736 5 771
spec 83 139 241
mp 724 772 773
mp 208 774 241
mp 691 720 775
= 717 596
= 682 1
imp 778 701
spec 101 717 241
spec 779 596 780
+ 5 631
= 1 551
= 551 1
+ 51 103
* 785 5
+ 51 118
* 787 17
= 788 1
+ 386 139
+ 397 137
= 791 1
+ 5 139
+ 17 137
= 794 25
refl 793
law 796
subst 795 139 631 647 797
+ 1 137
= 791 799
spec 53 5 241
refl 790
law 802
subst 800 386 5 801 803
subst 792 793 782 798 804
* 787 1
+ 52 643
= 806 807
+ 51 5
* 809 1
+ 52 56
= 810 811
all 812
spec 77 51 241
spec 813 103 814
spec 808 5 815
subst 789 790 782 805 816
* 1 17
= 551 818
= 198 1
+ 103 51
+ 1 118
= 119 822
spec 15 103 241
spec 823 51 824
+ 118 51
= 1 826
= 826 1
+ 103 0
s 829
+ 118 0
s 831
= 832 167
add0 103
law 834
refl 830
law 836
subst 833 829 103 835 837
addS 103 0
law 839
subst 828 830 259 838 840
refl 821
law 842
subst 827 821 259 841 843
subst 820 821 785 825 844
refl 596
law 846
subst 819 259 785 845 847
subst 784 786 782 817 848
subst 783 596 782 849 847
+ 631 5
spec 639 5 640
= 682 42
refl 717
law 854
subst 853 139 631 647 855
subst 778 851 782 852 856
subst 778 782 596 850 857
mp 777 781 858
mp 687 776 859
mp 606 681 860
mp 560 600 861
+ 564 1
= 863 118
imp 864 80
all 865
imp 866 80
* 118 5
= 570 868
imp 869 80
all 870
imp 871 80
imp 112 872
imp 867 873
s 581
+ 875 1
= 876 340
imp 877 80
all 878
imp 879 80
* 875 17
+ 881 1
* 340 5
= 882 883
imp 884 80
all 885
imp 886 80
imp 99 887
imp 880 888
all 889
s 752
+ 891 1
= 892 103
imp 893 80
all 894
imp 895 80
* 891 17
+ 897 1
= 898 139
imp 899 80
all 900
imp 901 80
imp 99 902
imp 896 903
all 904
all 905
spec 148 259 241
spec 906 17 907
spec 890 5 908
spec 874 1 909
mp 203 910 241
mp 99 911 241
mp 556 862 912
intro 913
intro 914
intro 915
gen 916
gen 917
gen 918
gen 919
mp 221 550 920
intro 921
= 1 5
imp 923 80
spec 189 1 241
spec 188 5 925
= 8 103
imp 927 80
all 928
imp 929 80
imp 235 930
spec 180 5 241
spec 931 1 932
mp 174 933 241
mp 178 926 934
= 17 1
imp 936 112
spec 101 5 241
spec 937 1 938
refl 1
law 940
subst 923 1 5 241 941
mp 95 939 942
mp 99 241 943
intro 944
mp 924 935 945
intro 946
gen 947
gen 948
mp 197 922 949
intro 950
spec 172 1 241
mp 166 952 241
spec 201 1 241
+ 198 5
= 955 1
= 1 103
= 1 124
refl 126
law 959
subst 958 126 17 241 960
refl 17
law 962
subst 957 17 126 961 963
= 955 119
= 1 17
refl 5
law 967
subst 966 5 167 241 968
+ 1 103
+ 51 970
+ 103 167
+ 118 6
= 1 973
= 973 1
+ 103 204
+ 118 809
= 977 1
+ 51 104
+ 118 5
+ 51 980
= 981 204
spec 823 1 824
refl 979
law 984
subst 982 104 970 983 985
+ 118 204
+ 51 119
= 987 988
+ 340 8
+ 5 341
= 990 991
all 992
spec 34 103 241
spec 993 51 994
spec 989 1 995
subst 978 979 971 986 996
= 973 119
refl 972
law 999
subst 998 167 204 458 1000
subst 975 976 971 997 1001
subst 974 972 971 1002 1000
+ 785 1
+ 787 5
= 1005 1
+ 787 1
= 1007 988
+ 809 1
+ 51 8
= 1009 1010
all 1011
spec 23 51 241
spec 1012 103 1013
spec 1008 1 1014
subst 1006 979 971 986 1015
= 955 13
refl 260
law 1018
subst 1017 259 785 845 1019
subst 956 1004 971 1016 1020
subst 956 971 972 1003 1021
subst 965 167 5 969 1022
subst 956 126 17 964 1023
mp 410 954 1024
intro 1025
mp 203 241 1026
intro 1027
gen 1028
mp 170 953 1029
intro 1030
dne 1031
mp 413 241 1032
intro 1033
= 103 1
= 103 104
subst 923 1 0 241 941
= 1 829
+ 17 0
add0 17
law 1040
refl 1039
law 1042
subst 1038 1039 17 1041 1043
subst 1036 0 1 1037 1044
subst 1035 25 5 241 1045
mp 37 241 1046
intro 1047
dne 1048
mp 413 241 1049
intro 1050
mp 166 1034 1051
intro 1052
dne 1053
mp 413 241 1054
intro 1055
gen 1056
mp 98 241 1057
intro 1058
dne 1059
intro 1060
intro 1061
gen 1062
gen 1063
mp 190 951 1064
intro 1065
imp 186 80
= 8 150
imp 1068 80
all 1069
imp 1070 80
imp 1067 1071
all 1072
imp 180 1073
all 1074
imp 88 80
= 8 0
imp 1077 80
all 1078
imp 1079 80
imp 1076 1080
all 1081
ind 180
spec 88 1 241
mp 88 241 1084
intro 1085
dne 1086
intro 1087
gen 1088
mp 1082 1083 1089
= 25 259
imp 1091 80
all 1092
imp 1093 80
= 8 198
imp 1095 80
all 1096
imp 1097 80
spec 157 1 241
spec 156 17 1099
= 119 5
imp 1101 80
all 1102
imp 1103 80
imp 1104 80
= 8 118
imp 1106 80
all 1107
imp 1108 80
imp 1105 1109
spec 1110 1 241
= 199 6
imp 1112 80
all 1113
imp 1114 80
imp 1104 1115
spec 157 17 241
spec 1116 1 1117
mp 112 1118 241
subst 284 167 5 969 1119
mp 413 241 1120
intro 1121
mp 235 1111 1122
mp 930 1100 1123
subst 1098 167 5 969 1124
mp 1094 241 1125
intro 1126
gen 1127
mp 170 953 1128
intro 1129
dne 1130
mp 1071 241 1131
intro 1132
= 8 259
imp 1134 80
all 1135
imp 1136 80
spec 88 6 241
subst 1137 0 1 1037 1138
mp 1071 241 1139
intro 1140
mp 166 1133 1141
intro 1142
dne 1143
intro 1144
gen 1145
intro 1146
gen 1147
mp 1075 1090 1148
mp 181 1066 1149
intro 1150
= 167 0
imp 1152 80
= 6 167
imp 1154 80
all 1155
imp 1156 80
imp 1153 1157
imp 172 1158
all 1159
= 0 0
imp 1161 80
= 0 167
imp 1163 80
all 1164
imp 1165 80
imp 1162 1166
ind 172
refl 0
law 1169
mp 1161 241 1170
intro 1171
dne 1172
intro 1173
mp 1167 1168 1174
= 167 167
spec 1155 1 241
refl 167
law 1178
mp 1176 1177 1179
intro 1180
intro 1181
intro 1182
gen 1183
mp 1160 1175 1184
mp 173 1151 1185
intro 1186
nz 1
law 1188
+ 5 167
= 1190 436
+ 1 6
= 1192 434
= 6 0
imp 1193 1194
+ 1 150
= 1196 13
= 150 5
imp 1197 1198
all 1199
spec 46 167 241
spec 1200 0 1201
spec 1195 5 1202
+ 17 6
= 1204 1
+ 150 5
= 1206 1
= 1 1039
add0 5
law 1209
refl 436
law 1211
subst 1208 436 5 1210 1212
subst 1207 5 436 1213 241
+ 51 13
= 1 1206
+ 51 17
+ 1217 5
= 1218 1
+ 51 18
= 1220 204
= 25 42
spec 15 5 241
spec 1222 1 1223
refl 1010
law 1225
subst 1221 8 13 1224 1226
+ 1217 1
+ 51 25
= 1228 1229
spec 1012 5 1013
spec 1230 1 1231
subst 1219 1010 1215 1227 1232
= 1206 13
= 150 1
spec 1222 51 1223
+ 17 51
= 1 1237
= 1237 1
s 1039
= 1240 167
refl 437
law 1242
subst 1241 436 5 1210 1243
addS 5 0
law 1245
subst 1239 437 6 1244 1246
refl 431
law 1248
subst 1238 431 6 1247 1249
subst 1235 431 809 1236 1250
refl 7
law 1252
subst 1234 6 809 1251 1253
subst 1207 1009 1215 1233 1254
subst 1216 7 1215 1255 1253
+ 5 204
+ 17 809
= 1258 1
+ 17 204
= 1260 1229
+ 103 8
+ 5 104
= 1262 1263
all 1264
spec 34 5 241
spec 1265 51 1266
spec 1261 1 1267
subst 1259 1010 1215 1227 1268
= 1204 25
refl 1190
law 1271
subst 1270 167 204 458 1272
subst 1205 1257 1215 1269 1273
subst 1205 1215 7 1256 1274
subst 1205 7 436 1214 1275
mp 1191 1203 1276
mp 1152 1189 1277
mp 80 241 1278
intro 1279
gen 1280
mp 161 241 1281
intro 1282
dne 1283
intro 1284
gen 1285
mp 164 1187 1286
intro 1287
= 260 150
imp 1289 80
all 1290
imp 1291 80
spec 1290 1 241
+ 259 5
= 1294 167
= 1 126
refl 25
law 1297
subst 1296 25 5 241 1298
subst 966 5 25 1299 968
= 1294 1
+ 51 42
s 25
s 126
= 1 1304
= 1304 1
+ 42 51
+ 5 103
+ 1308 51
= 1309 1
+ 1 1217
= 1257 1010
spec 34 1 241
spec 33 51 1313
spec 1312 17 1314
+ 1 1237
+ 5 821
= 1317 8
= 104 970
spec 15 17 241
spec 1319 51 1320
refl 1316
law 1322
subst 1318 1237 1217 1321 1323
+ 1308 1
= 1325 1263
spec 23 1 241
spec 22 17 1327
spec 1326 51 1328
subst 1310 1316 1311 1324 1329
subst 1310 1311 1302 1315 1330
s 42
= 1 1309
+ 42 0
s 1334
+ 1308 0
s 1336
= 1337 167
add0 42
law 1339
refl 1335
law 1341
subst 1338 1334 42 1340 1342
addS 42 0
law 1344
subst 1310 1335 1332 1343 1345
refl 1307
law 1347
subst 1333 1307 1332 1346 1348
= 1304 167
spec 1319 1 1320
refl 1303
law 1352
subst 1350 25 42 1351 1353
subst 1306 1332 1307 1349 1354
subst 1306 1307 1302 1331 1355
subst 1305 1303 1302 1356 1353
+ 785 5
= 1358 1
+ 51 126
= 1360 204
refl 1229
law 1362
subst 1361 25 42 1351 1363
= 1004 979
spec 1012 17 1013
spec 1365 1 1366
subst 1359 1229 1302 1364 1367
= 1294 13
= 259 1
= 1 821
= 821 1
= 830 167
refl 1240
law 1374
subst 1373 1039 17 1041 1375
addS 17 0
law 1377
subst 1372 1240 150 1376 1378
refl 1237
law 1380
subst 1371 1237 150 1379 1381
subst 1370 1237 1217 1321 1382
refl 151
law 1384
subst 1369 150 1217 1383 1385
subst 1301 1228 1302 1368 1386
subst 1301 1302 1303 1357 1387
subst 1295 25 5 1300 1388
mp 152 1293 1389
intro 1390
mp 1292 241 1391
intro 1392
gen 1393
mp 98 241 1394
intro 1395
dne 1396
intro 1397
gen 1398
gen 1399
mp 158 1288 1400
intro 1401
= 725 137
imp 1403 80
all 1404
imp 1405 80
= 737 561
imp 1407 80
all 1408
imp 1409 80
+ 631 643
+ 561 1411
= 1412 137
spec 1408 1411 241
+ 636 61
+ 582 1415
* 1 103
= 1416 1417
+ 340 5
= 1 340
+ 581 17
= 1 1421
refl 1419
law 1423
subst 1422 1419 118 241 1424
refl 118
law 1426
subst 1420 118 1419 1425 1427
* 1421 5
+ 636 1429
+ 582 1430
* 1421 1
= 1431 1432
= 1 980
refl 104
law 1435
subst 1434 104 17 241 1436
subst 957 17 104 1437 963
= 1431 1
* 1 340
* 103 340
+ 631 1441
+ 1440 1442
+ 61 1443
* 1419 104
* 1421 980
= 1 1446
= 1446 1
+ 5 340
* 1449 970
+ 17 581
+ 5 118
* 1451 1452
= 1453 1
+ 61 631
+ 1440 1441
+ 1455 1456
* 5 17
+ 1458 636
* 5 581
* 118 581
+ 1460 1461
+ 1459 1462
= 1463 1
+ 631 1456
+ 61 1465
+ 636 1462
+ 1458 1467
+ 1458 1
= 1468 1469
+ 1460 1
+ 636 1471
+ 1460 637
= 1472 1473
+ 1441 8
+ 1441 1
+ 5 1476
= 1475 1477
all 1478
spec 34 631 241
spec 1479 1440 1480
spec 1474 1441 1481
refl 1466
law 1483
subst 1470 1465 1443 1482 1484
+ 1459 1
+ 1458 637
= 1486 1487
* 17 103
+ 1489 5
+ 1490 1
+ 1489 8
= 1491 1492
all 1493
spec 23 61 241
spec 1494 631 1495
spec 1488 1456 1496
subst 1464 1466 1444 1485 1497
* 5 970
* 340 970
+ 1499 1500
* 17 1452
* 581 1452
+ 1502 1503
= 1504 1
+ 1455 1500
+ 1459 1503
= 1507 1486
= 1503 1
* 340 1
+ 1510 561
* 581 5
+ 1512 582
= 1513 1
+ 1440 561
+ 1460 582
= 1516 1471
* 581 1
* 1 581
= 1518 1519
spec 63 340 241
spec 1520 103 1521
refl 1515
law 1523
subst 1517 561 1441 1522 1524
+ 1 582
= 1513 1526
spec 1520 1 1521
refl 1511
law 1529
subst 1527 1510 1440 1528 1530
subst 1514 1515 1456 1525 1531
* 581 8
+ 1512 1518
= 1533 1534
* 752 8
* 752 5
* 752 1
+ 1537 1538
= 1536 1539
all 1540
spec 71 340 241
spec 1541 1 1542
spec 1535 103 1543
subst 1509 1511 1456 1532 1544
refl 1506
law 1546
subst 1508 1500 1456 1545 1547
+ 1 1503
= 1504 1549
= 1502 1
+ 56 631
+ 66 636
= 1553 638
= 67 818
spec 63 5 241
spec 1555 1 1556
refl 1552
law 1558
subst 1554 56 61 1557 1559
* 103 8
* 103 1
+ 139 1562
= 1561 1563
all 1564
spec 71 5 241
spec 1565 1 1566
spec 69 103 1567
subst 1551 1552 1455 1560 1568
refl 1501
law 1570
subst 1550 1499 1455 1569 1571
subst 1505 1506 1457 1548 1572
* 1451 1
+ 67 1518
= 1574 1575
* 126 1
+ 1562 56
= 1577 1578
all 1579
spec 77 5 241
spec 1580 340 1581
spec 1576 970 1582
subst 1454 1501 1457 1573 1583
subst 1454 1457 1444 1498 1584
* 1449 104
* 1451 980
= 1587 1574
refl 1586
law 1589
subst 1588 104 970 983 1590
* 1 980
= 1446 1592
+ 581 1
+ 1 581
= 1594 1595
spec 15 340 241
spec 1596 5 1597
refl 1445
law 1599
subst 1593 1419 1449 1598 1600
subst 1448 1586 1450 1591 1601
subst 1448 1450 1444 1585 1602
subst 1447 1445 1444 1603 1600
+ 1440 631
+ 61 1605
+ 1441 1606
+ 1460 636
+ 1458 1608
+ 1461 1609
= 1610 1
+ 1441 1605
+ 61 1612
+ 1461 1608
+ 1458 1614
= 1615 1469
= 1614 1
+ 1441 631
+ 1440 1618
+ 1461 636
+ 1460 1620
= 1621 1471
+ 1461 1
+ 1 1461
= 1623 1624
spec 15 1441 241
spec 1625 631 1626
refl 1619
law 1628
subst 1622 1618 1442 1627 1629
+ 1461 1471
+ 1460 1623
= 1631 1632
* 340 752
+ 1634 8
+ 1634 1
+ 5 1636
= 1635 1637
all 1638
spec 34 1441 241
spec 1639 1440 1640
spec 1633 631 1641
subst 1617 1619 1443 1630 1642
refl 1613
law 1644
subst 1616 1612 1443 1643 1645
+ 1461 1469
+ 1458 1623
= 1647 1648
spec 1639 61 1640
spec 1649 1605 1650
subst 1611 1613 1444 1646 1651
* 1419 1
+ 631 1653
+ 1441 1654
+ 1461 1430
= 1656 1623
= 1430 1
+ 61 1440
+ 631 1659
+ 1458 1460
+ 636 1661
= 1662 1
+ 631 1440
+ 61 1664
+ 636 1460
+ 1458 1666
= 1667 1469
spec 639 1440 640
refl 1665
law 1670
subst 1668 1664 1605 1669 1671
+ 636 1469
= 1673 1487
spec 1479 61 1480
spec 1674 1440 1675
subst 1663 1665 1606 1672 1676
= 1430 637
= 1429 1
* 1449 1
* 1451 5
= 1681 1
+ 56 1510
+ 66 1512
= 1684 1
+ 61 1510
+ 1458 1512
= 1687 1469
refl 1686
law 1689
subst 1688 1510 1440 1528 1690
+ 1 1512
= 1684 1692
refl 1683
law 1694
subst 1693 56 61 1557 1695
subst 1685 1686 1659 1691 1696
spec 1576 1 1582
subst 1682 1683 1659 1697 1698
= 1429 61
refl 1653
law 1701
subst 1700 1419 1449 1598 1702
subst 1679 1680 1659 1699 1703
refl 1654
law 1705
subst 1678 1653 1659 1704 1706
subst 1658 1660 1606 1677 1707
refl 1655
law 1709
subst 1657 1654 1606 1708 1710
+ 1 1430
= 1431 1712
+ 561 1654
refl 1714
law 1715
subst 1713 561 1441 1522 1716
subst 1439 1655 1607 1711 1717
subst 1439 1607 1444 1652 1718
subst 1439 1444 1445 1604 1719
subst 1433 104 17 1438 1720
subst 1418 1419 118 1428 1721
mp 1413 1414 1722
intro 1723
mp 1410 241 1724
intro 1725
gen 1726
mp 107 241 1727
intro 1728
dne 1729
mp 1406 241 1730
intro 1731
gen 1732
mp 122 241 1733
intro 1734
dne 1735
intro 1736
intro 1737
gen 1738
gen 1739
gen 1740
gen 1741
mp 149 1402 1742
intro 1743
+ 340 103
+ 1745 1
= 1746 124
imp 1747 80
all 1748
imp 1749 80
+ 581 118
+ 1751 1
= 1752 1745
imp 1753 80
all 1754
imp 1755 80
+ 1745 8
= 1757 124
spec 1754 8 241
+ 1751 18
= 1760 970
+ 1421 1
= 1760 1762
= 1760 1
+ 103 340
+ 5 1765
+ 1 1766
+ 1419 104
+ 1421 980
= 1 1769
= 1769 1
+ 1449 970
+ 1451 1452
= 1773 1
+ 1 1765
+ 5 1775
spec 1265 1 1266
spec 32 1765 1777
+ 340 970
+ 5 1779
+ 581 1452
+ 17 1781
= 1782 25
= 1781 1
+ 1 1745
+ 5 1751
= 1786 8
spec 1596 103 1597
refl 1785
law 1789
subst 1787 1745 1765 1788 1790
+ 581 8
+ 5 1594
= 1792 1793
+ 752 8
+ 752 1
+ 5 1796
= 1795 1797
all 1798
spec 34 340 241
spec 1799 1 1800
spec 1794 103 1801
subst 1784 1785 1775 1791 1802
refl 1780
law 1804
subst 1783 1779 1775 1803 1805
+ 1451 1
+ 17 1594
= 1807 1808
+ 126 1
= 1810 1262
all 1811
spec 23 5 241
spec 1812 340 1813
spec 1809 970 1814
subst 1774 1780 1776 1806 1815
subst 1774 1776 1767 1778 1816
+ 1449 104
+ 1451 980
= 1819 1807
refl 1818
law 1821
subst 1820 104 970 983 1822
+ 1 980
= 1769 1824
refl 1768
law 1826
subst 1825 1419 1449 1598 1827
subst 1771 1818 1772 1823 1828
subst 1771 1772 1767 1817 1829
subst 1770 1768 1767 1830 1827
+ 1765 13
+ 118 581
+ 5 17
+ 1833 1834
= 1835 1
+ 1 1449
+ 103 1837
+ 5 1451
+ 118 1839
= 1840 1
+ 103 1449
+ 1 1842
+ 118 1451
+ 5 1844
= 1845 8
+ 118 25
+ 17 119
= 1847 1848
spec 993 5 994
spec 1849 340 1850
refl 1843
law 1852
subst 1846 1842 1766 1851 1853
+ 118 8
+ 5 119
= 1855 1856
spec 993 1 994
spec 1857 1449 1858
subst 1841 1843 1767 1854 1859
+ 340 13
+ 103 1861
+ 581 1834
+ 118 1863
= 1864 119
= 1863 1
+ 1 1419
+ 5 1421
= 1868 8
refl 1867
law 1870
subst 1869 1419 1449 1598 1871
spec 1794 5 1801
subst 1866 1867 1837 1872 1873
refl 1862
law 1875
subst 1865 1861 1837 1874 1876
+ 1833 1
+ 118 1594
= 1878 1879
+ 1419 1
= 1881 990
all 1882
spec 23 103 241
spec 1883 340 1884
spec 1880 13 1885
subst 1836 1862 1838 1877 1886
subst 1836 1838 1767 1860 1887
+ 1765 8
+ 1833 18
= 1890 1878
refl 1889
law 1892
subst 1891 8 13 1224 1893
+ 1 18
= 1760 1895
refl 1757
law 1897
subst 1896 1745 1765 1788 1898
subst 1764 1889 1832 1894 1899
subst 1764 1832 1767 1888 1900
subst 1764 1767 1768 1831 1901
subst 1763 104 17 1438 1902
subst 1761 1419 118 1428 1903
mp 1758 1759 1904
intro 1905
mp 1756 241 1906
intro 1907
gen 1908
mp 107 241 1909
intro 1910
dne 1911
mp 1750 241 1912
intro 1913
gen 1914
mp 122 241 1915
intro 1916
dne 1917
intro 1918
intro 1919
gen 1920
gen 1921
gen 1922
gen 1923
mp 136 1744 1924
intro 1925
= 119 17
imp 1927 80
all 1928
imp 1929 80
= 1855 17
spec 343 8 241
+ 340 18
= 1933 1
= 1933 13
= 1 118
+ 340 17
= 1 1937
refl 980
law 1939
subst 1938 980 103 241 1940
refl 103
law 1942
subst 1936 103 980 1941 1943
+ 1 1452
+ 980 1
+ 1937 5
= 1 1947
= 1947 1
+ 1452 1
+ 17 340
+ 1951 5
= 1952 1
+ 5 822
spec 32 118 1777
+ 17 1419
= 1956 25
+ 1 340
= 341 1958
spec 15 118 241
spec 1959 1 1960
refl 1856
law 1962
subst 1957 119 822 1961 1963
+ 1951 1
+ 17 341
= 1965 1966
spec 1812 118 1813
spec 1967 1 1968
subst 1953 1856 1954 1964 1969
subst 1953 1954 1945 1955 1970
= 1947 13
spec 1959 5 1960
refl 1946
law 1974
subst 1972 980 1452 1973 1975
subst 1949 1950 1945 1971 1976
subst 1948 1946 1945 1977 1975
+ 118 13
+ 340 1834
= 1980 1
+ 5 1937
= 1982 8
refl 1824
law 1984
subst 1983 980 1452 1973 1985
all 1794
spec 34 118 241
spec 1987 1 1988
spec 992 5 1989
subst 1981 1824 1945 1986 1990
= 1933 341
refl 1855
law 1993
subst 1992 8 13 1224 1994
subst 1934 1979 1945 1991 1995
subst 1934 1945 1946 1978 1996
subst 1935 980 103 1944 1997
subst 1934 104 17 1438 1998
mp 1931 1932 1999
intro 2000
mp 345 241 2001
intro 2002
gen 2003
mp 107 241 2004
intro 2005
dne 2006
mp 1930 241 2007
intro 2008
gen 2009
mp 107 241 2010
intro 2011
dne 2012
intro 2013
intro 2014
gen 2015
gen 2016
gen 2017
mp 117 1926 2018
intro 2019
= 436 1
spec 97 0 241
= 1039 1
subst 2023 5 1 241 1210
mp 2021 2022 2024
intro 2025
intro 2026
gen 2027
gen 2028
mp 102 2020 2029
intro 2030
= 428 167
spec 91 51 241
= 1 6
subst 2034 167 204 458 1179
subst 433 204 167 2035 430
mp 2032 2033 2036
intro 2037
gen 2038
mp 94 2031 2039
intro 2040
spec 86 1 241
spec 3 1 241
mp 3 2042 2043
intro 2044
gen 2045
mp 89 2041 2046
intro 2047
= 434 1
spec 81 0 241
mp 2049 2050 440
intro 2051
gen 2052
mp 84 2048 2053
intro 2054
+ 103 17
* 2056 5
= 2057 1
* 1 18
* 5 2056
= 2060 1
+ 818 61
+ 631 1458
= 2063 1
+ 67 61
+ 139 1458
+ 139 1
= 2066 2067
spec 63 1 241
spec 62 5 2069
refl 2065
law 2071
subst 2068 61 56 2070 2072
+ 1 1458
= 2063 2074
spec 62 17 2069
refl 2062
law 2077
subst 2075 818 67 2076 2078
subst 2064 2065 74 2073 2079
* 5 104
+ 631 56
= 2081 2082
spec 71 1 241
spec 70 17 2084
spec 2083 5 2085
subst 2061 2062 74 2080 2086
* 2056 1
* 1 2056
= 2088 2089
spec 63 18 241
spec 2090 1 2091
subst 2058 2059 74 2087 2092
gen 2093
gen 2094
gen 2095
mp 78 2055 2096
intro 2097
* 17 1190
* 17 167
+ 66 2100
= 2099 2101
imp 69 2102
all 2103
* 5 434
* 5 0
+ 56 2106
= 2105 2107
ind 69
* 17 436
= 2110 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2114 2115
* 17 0
= 1 2117
mul0 5
law 2119
refl 2106
law 2121
subst 2118 2106 0 2120 2122
refl 2113
law 2124
subst 2116 0 2106 2123 2125
= 1 2114
add0 56
law 2128
subst 2127 2113 56 2129 2125
subst 2112 2113 2107 2126 2130
= 2110 67
refl 2105
law 2133
subst 2132 434 1 440 2134
subst 2111 56 2107 2131 2135
mp 2108 2109 2136
* 103 1204
= 2138 1
* 17 9
s 18
* 103 2141
= 2142 1
+ 65 17
* 103 18
+ 2145 103
= 2146 1
+ 68 17
* 103 17
+ 2149 139
+ 2150 103
= 2151 1
+ 67 17
+ 66 2153
+ 139 103
+ 2149 2155
+ 2149 1
= 2156 2157
* 103 6
= 1 2159
mulS 17 1
law 2161
refl 2100
law 2163
subst 2160 2100 2153 2162 2164
refl 2154
law 2166
subst 2158 2153 2100 2165 2167
+ 2150 1
+ 2149 2067
= 2169 2170
* 118 103
+ 2172 5
+ 2173 1
+ 2172 8
= 2174 2175
all 2176
spec 23 66 241
spec 2177 67 2178
spec 2171 17 2179
subst 2152 2154 2101 2168 2180
= 2146 970
refl 2144
law 2183
subst 2182 65 68 241 2184
subst 2147 2148 2101 2181 2185
mulS 17 8
law 2187
subst 2143 2144 2101 2186 2188
= 2138 1562
addS 5 1
law 2191
refl 2099
law 2193
subst 2190 1190 9 2192 2194
subst 2139 2140 2101 2189 2195
intro 2196
gen 2197
mp 2104 2137 2198
gen 2199
gen 2200
mp 72 2098 2201
intro 2202
* 5 167
* 167 5
= 2204 2205
imp 62 2206
all 2207
* 1 0
= 2209 48
ind 62
= 2106 1
* 0 5
= 1 2213
spec 49 1 241
refl 48
law 2216
subst 2214 48 0 2215 2217
mul0 1
law 2219
subst 2212 0 48 2218 2220
mp 2210 2211 2221
* 17 6
= 2223 1
+ 56 5
+ 66 17
= 2226 1
+ 61 5
* 6 17
= 1 2229
spec 59 1 241
spec 58 5 2231
refl 2205
law 2233
subst 2230 2205 2228 2232 2234
= 2226 42
refl 2225
law 2237
subst 2236 56 61 241 2238
subst 2227 2228 2205 2235 2239
mulS 5 1
law 2241
subst 2224 2225 2205 2240 2242
intro 2243
gen 2244
mp 2208 2222 2245
gen 2246
mp 64 2203 2247
intro 2248
* 6 167
+ 2204 167
= 2250 2251
imp 58 2252
all 2253
* 167 0
+ 2209 0
= 2255 2256
ind 58
* 6 0
= 2259 1
= 0 1
+ 2106 0
= 1 2262
add0 2209
law 2264
refl 2256
law 2266
subst 2263 2256 2209 2265 2267
= 1 2106
refl 2209
law 2270
subst 2269 2209 0 2220 2271
subst 2261 2209 2256 2268 2272
mul0 167
law 2274
subst 2260 0 2256 2273 2275
mp 2257 2258 2276
* 150 6
= 2278 1
+ 55 6
* 150 5
+ 2281 150
= 2282 1
+ 57 6
+ 66 5
+ 2285 150
= 2286 1
+ 57 5
s 2288
+ 2285 17
s 2290
= 2291 1
+ 2225 1
s 2293
+ 2226 5
s 2295
= 2296 1
+ 2225 167
+ 2226 6
= 2299 1192
= 1 2223
refl 2204
law 2302
subst 2301 2204 2225 2242 2303
refl 2298
law 2305
subst 2300 2225 2204 2304 2306
= 1 2299
addS 2225 1
law 2309
subst 2308 2298 2294 2310 2306
subst 2297 2298 2251 2307 2311
= 2291 167
+ 2285 1
+ 2115 5
= 2314 2315
+ 2149 5
+ 2317 1
+ 2157 5
= 2318 2319
all 2320
spec 29 56 241
spec 2321 1 2322
spec 2316 5 2323
refl 2289
law 2325
subst 2313 2288 2293 2324 2326
subst 2292 2294 2251 2312 2327
addS 57 5
law 2329
subst 2287 2289 2251 2328 2330
= 2282 1196
refl 2280
law 2333
subst 2332 55 57 241 2334
subst 2283 2284 2251 2331 2335
mulS 6 1
law 2337
subst 2279 2280 2251 2336 2338
intro 2339
gen 2340
mp 2254 2277 2341
gen 2342
mp 60 2249 2343
intro 2344
* 51 167
= 2346 167
imp 53 2347
all 2348
* 51 0
= 2350 0
ind 53
mul0 51
law 2353
mp 2351 2352 2354
* 51 6
= 2356 1
+ 52 51
+ 386 51
= 2359 1
+ 52 0
s 2361
+ 386 0
s 2363
= 2364 1
subst 450 52 1 241 453
= 2364 167
add0 52
law 2368
refl 2362
law 2370
subst 2367 2361 52 2369 2371
subst 2365 417 167 2366 2372
addS 52 0
law 2374
subst 2360 2362 167 2373 2375
mulS 51 1
law 2377
subst 2357 2358 167 2376 2378
intro 2379
gen 2380
mp 2349 2355 2381
mp 54 2345 2382
intro 2383
* 0 167
= 2385 0
imp 49 2386
all 2387
* 0 0
= 2389 0
ind 49
mul0 0
law 2392
mp 2390 2391 2393
* 0 6
= 2395 1
+ 48 0
+ 2213 0
= 2398 1
add0 48
law 2400
subst 2399 48 0 241 2401
mulS 0 1
law 2403
subst 2396 2397 0 2402 2404
intro 2405
gen 2406
mp 2388 2394 2407
mp 50 2384 2408
intro 2409
= 104 25
= 103 17
imp 2411 2412
= 119 8
= 118 5
imp 2414 2415
all 2416
spec 40 17 241
spec 2417 5 2418
spec 2413 1 2419
= 126 1
= 1308 1
spec 14 5 429
subst 2422 13 8 2423 241
subst 2421 42 8 2424 1351
mp 36 2420 2425
intro 2426
gen 2427
gen 2428
gen 2429
mp 47 2410 2430
intro 2431
+ 17 167
= 2433 1190
imp 2434 37
imp 38 2435
all 2436
= 436 434
imp 2438 95
ind 38
subst 2023 434 1 440 241
subst 936 436 1 2441 1213
intro 2442
mp 2439 2440 2443
= 1303 9
inj 25 8
law 2446
+ 103 6
= 2448 1
subst 2449 1190 9 2192 241
= 1 2448
addS 17 1
law 2452
refl 2433
law 2454
subst 2451 2433 1303 2453 2455
subst 1306 2433 9 2450 2456
mp 2445 2447 2457
mp 36 241 2458
intro 2459
intro 2460
gen 2461
mp 2437 2444 2462
gen 2463
gen 2464
mp 41 2432 2465
intro 2466
+ 103 18
= 2468 1
+ 2056 5
= 2470 1
+ 1834 1
+ 17 103
+ 2473 1
+ 17 104
= 2474 2475
spec 1812 17 1813
spec 2476 1 2477
= 2470 13
spec 1319 5 1320
refl 19
law 2481
subst 2479 18 1834 2480 2482
subst 2471 2472 31 2478 2483
= 1 2470
+ 2056 1
+ 103 25
= 2486 2487
= 1946 1855
all 2489
spec 23 17 241
spec 2490 5 2491
spec 2488 1 2492
subst 2485 19 20 2493 2482
subst 2469 19 31 2484 2494
gen 2495
gen 2496
gen 2497
mp 35 2467 2498
intro 2499
+ 17 13
+ 126 17
= 1 2502
spec 2490 1 2491
spec 1811 5 2504
refl 26
law 2506
subst 2503 26 2501 2505 2507
= 2468 104
refl 20
law 2510
subst 2509 8 13 1224 2511
subst 2469 2501 26 2508 2512
subst 2471 20 26 2513 2493
gen 2514
gen 2515
gen 2516
mp 30 2500 2517
intro 2518
+ 18 167
+ 17 1190
= 2520 2521
imp 21 2522
all 2523
+ 8 0
+ 5 434
= 2525 2526
ind 21
+ 18 0
= 2529 1
= 18 25
= 1 436
refl 434
law 2533
subst 2532 434 1 440 2534
refl 8
law 2536
subst 2531 1 434 2535 2537
add0 8
law 2539
subst 2530 8 2526 2538 2540
mp 2527 2528 2541
+ 2056 6
= 2543 1
s 19
s 2470
= 2546 1
s 20
s 2468
= 2549 1
+ 17 9
+ 103 2141
= 2552 104
= 1 1204
subst 2554 1190 9 2192 1272
refl 2551
law 2556
subst 2553 9 1190 2555 2557
= 1 2552
addS 17 8
law 2560
subst 2559 2551 2548 2561 2557
subst 2550 2551 2521 2558 2562
= 2546 167
refl 2545
law 2565
subst 2564 19 20 241 2566
subst 2547 2548 2521 2563 2567
addS 18 1
law 2569
subst 2544 2545 2521 2568 2570
intro 2571
gen 2572
mp 2524 2542 2573
gen 2574
gen 2575
mp 24 2519 2576
intro 2577
+ 167 5
= 1190 2579
imp 14 2580
all 2581
= 434 2
ind 14
+ 0 5
= 1 2585
refl 2
law 2587
subst 2586 2 1 2043 2588
subst 2021 1 2 2589 440
mp 2583 2584 2590
= 2141 1
s 13
+ 6 17
= 1 2594
spec 11 1 241
spec 10 5 2596
refl 2579
law 2598
subst 2595 2579 2593 2597 2599
= 2141 167
refl 9
law 2602
subst 2601 8 13 241 2603
subst 2592 2593 2579 2600 2604
subst 1205 9 2579 2605 2192
intro 2606
gen 2607
mp 2582 2591 2608
gen 2609
mp 16 2578 2610
intro 2611
+ 6 167
s 1190
= 2613 2614
imp 10 2615
all 2616
+ 167 0
= 2618 435
ind 10
+ 6 0
= 2621 1
subst 1154 1 434 2535 1179
add0 167
law 2624
subst 2622 167 435 2623 2625
mp 2619 2620 2626
+ 150 6
= 2628 1
s 7
s 1206
= 2631 1
s 9
s 2141
= 2634 167
refl 2633
law 2636
subst 2635 9 1190 2555 2637
= 2631 167
refl 2630
law 2640
subst 2639 7 9 241 2641
subst 2632 2633 2614 2638 2642
addS 6 1
law 2644
subst 2629 2630 2614 2643 2645
intro 2646
gen 2647
mp 2617 2627 2648
gen 2649
mp 12 2612 2650
intro 2651
+ 0 167
= 2653 167
imp 3 2654
all 2655
+ 0 0
= 2657 0
ind 3
add0 0
law 2660
mp 2658 2659 2661
+ 0 6
= 2663 1
s 2
s 2585
= 2666 167
refl 2665
law 2668
subst 2667 2 1 241 2669
addS 0 1
law 2671
subst 2664 2665 167 2670 2672
intro 2673
gen 2674
mp 2656 2662 2675
mp 4 2652 2676"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 8 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ n1) + n2) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))) → (∃ n2 : Nat, (((Nat.succ n1) + n2) = n0)))))) :=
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
