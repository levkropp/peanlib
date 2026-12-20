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
  peanis_table% "v n1
* 0 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 0
* 12 12
= 11 13
imp 14 6
all 15
imp 16 6
imp 17 6
imp 9 18
imp 19 6
imp 20 6
all 21
imp 22 6
all 23"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
s 17
+ 121 1
= 122 6
imp 123 83
all 124
imp 125 83
imp 102 126
all 127
all 128
= 7 5
imp 130 83
all 131
imp 132 83
imp 133 83
all 134
= 1 0
imp 136 83
s 1
= 5 138
imp 139 83
all 140
imp 141 83
imp 137 142
all 143
imp 102 83
= 8 17
imp 146 83
all 147
imp 148 83
imp 145 149
all 150
all 151
imp 98 83
= 122 5
imp 154 83
all 155
imp 156 83
imp 153 157
imp 102 158
all 159
all 160
imp 149 98
imp 102 162
all 163
all 164
* 0 0
+ 166 1
= 167 0
imp 168 83
all 169
imp 170 83
+ 51 1
* 51 51
= 172 173
imp 174 83
all 175
imp 176 83
imp 177 83
imp 171 178
imp 179 83
= 7 17
imp 181 83
all 182
imp 183 83
imp 145 184
all 185
all 186
imp 157 83
imp 188 149
all 189
all 190
* 5 5
s 192
+ 193 1
* 6 6
= 194 195
imp 196 83
all 197
imp 198 83
all 199
+ 192 1
= 201 192
imp 202 83
all 203
imp 204 83
imp 199 83
imp 205 206
imp 207 83
all 208
= 201 17
imp 210 83
all 211
imp 212 83
= 122 195
imp 214 83
all 215
imp 216 83
imp 217 83
imp 213 218
imp 219 83
s 106
= 201 221
imp 222 83
all 223
imp 224 83
s 221
+ 226 1
= 227 195
imp 228 83
all 229
imp 230 83
imp 231 83
imp 225 232
imp 233 83
imp 234 83
all 235
imp 236 83
imp 220 237
all 238
all 239
imp 220 83
all 241
imp 242 83
= 201 121
imp 244 83
all 245
imp 246 83
s 121
+ 248 1
= 249 195
imp 250 83
all 251
imp 252 83
imp 253 83
imp 247 254
imp 255 83
imp 256 83
all 257
imp 258 83
imp 243 259
all 260
= 201 0
imp 262 83
all 263
imp 264 83
= 172 195
imp 266 83
all 267
imp 268 83
imp 269 83
imp 265 270
imp 271 83
imp 272 83
all 273
imp 274 83
ind 243
hyp
spec 273 0 277
mp 180 278 277
intro 279
mp 275 276 280
= 201 106
imp 282 83
all 283
imp 284 83
+ 221 1
= 286 195
imp 287 83
all 288
imp 289 83
imp 290 83
imp 285 291
imp 292 83
v n4
s 294
= 201 295
imp 296 83
all 297
imp 298 83
s 295
+ 300 1
= 301 195
imp 302 83
all 303
imp 304 83
imp 305 83
imp 299 306
imp 307 83
imp 308 83
all 309
imp 310 83
imp 293 311
spec 239 5 277
spec 312 1 313
mp 220 314 277
mp 237 277 315
intro 316
gen 317
mp 242 277 318
intro 319
dne 320
intro 321
gen 322
mp 261 281 323
intro 324
+ 195 1
= 326 121
imp 327 83
all 328
imp 329 83
s 6
* 331 331
= 249 332
imp 333 83
all 334
imp 335 83
imp 336 83
imp 330 337
imp 338 83
spec 235 138 277
* 121 121
+ 341 1
= 342 5
imp 343 83
all 344
imp 345 83
* 248 248
= 7 347
imp 348 83
all 349
imp 350 83
imp 351 83
imp 346 352
imp 353 83
* 138 138
= 8 341
imp 356 83
all 357
imp 358 83
= 195 1
imp 359 360
imp 346 361
spec 164 355 277
spec 362 6 363
= 227 5
imp 365 83
all 366
imp 367 83
imp 368 83
= 8 221
imp 370 83
all 371
imp 372 83
imp 369 373
spec 190 6 277
spec 374 355 375
mp 254 376 277
mp 330 364 377
mp 217 277 277
intro 379
intro 380
mp 219 277 381
intro 382
dne 383
mp 217 378 384
spec 208 138 277
subst 354 355 6 385 386
mp 339 340 387
intro 388
mp 237 277 389
intro 390
spec 235 1 277
= 25 121
imp 393 83
all 394
imp 395 83
* 17 17
+ 397 1
= 398 106
imp 399 83
all 400
imp 401 83
= 398 5
imp 403 83
all 404
imp 405 83
imp 115 406
imp 402 407
* 106 106
+ 409 1
= 410 17
imp 411 83
all 412
imp 413 83
= 410 5
imp 415 83
all 416
imp 417 83
imp 102 418
imp 414 419
all 420
* 1 1
spec 119 422 277
spec 421 5 423
spec 408 6 424
mp 213 277 277
intro 426
intro 427
mp 219 277 428
intro 429
dne 430
mp 213 425 431
spec 96 5 277
mp 396 432 433
mp 247 277 434
mp 253 435 277
intro 436
mp 256 392 437
intro 438
mp 237 277 439
intro 440
mp 254 391 441
intro 442
dne 443
intro 444
gen 445
gen 446
mp 240 325 447
intro 448
spec 86 422 277
mp 205 277 450
spec 199 1 277
mp 199 451 452
intro 453
gen 454
mp 209 449 455
intro 456
s 422
+ 1 1
+ 458 459
= 460 355
spec 197 459 277
+ 5 5
+ 193 463
= 464 1
+ 1 422
+ 1 466
+ 51 467
= 1 195
* 172 172
+ 51 5
* 471 471
= 472 1
+ 172 466
+ 471 1
+ 51 8
= 475 476
all 477
spec 23 51 277
spec 478 1 479
spec 477 466 480
* 51 172
* 1 172
+ 482 483
* 51 471
* 5 471
+ 485 486
= 487 1
+ 172 483
+ 471 486
= 490 475
= 486 1
+ 52 422
* 5 51
+ 494 192
+ 1 192
= 495 496
spec 53 1 277
refl 493
law 499
subst 497 52 1 498 500
* 5 172
+ 494 59
= 502 503
spec 74 1 277
spec 73 51 505
spec 504 1 506
subst 492 493 466 501 507
refl 489
law 509
subst 491 483 466 508 510
+ 1 486
= 487 512
= 485 1
+ 173 55
* 51 5
+ 173 516
= 517 1
+ 51 55
+ 51 516
= 520 172
spec 56 1 277
refl 519
law 523
subst 521 55 1 522 524
+ 1 516
= 517 526
spec 56 51 277
refl 515
law 529
subst 527 173 51 528 530
subst 518 519 172 525 531
= 482 515
* 51 8
+ 516 55
= 534 535
all 536
spec 74 51 277
spec 537 51 538
spec 533 1 539
subst 514 515 172 532 540
refl 484
law 542
subst 513 482 172 541 543
subst 488 489 474 511 544
* 471 1
+ 55 59
= 546 547
all 548
spec 80 51 277
spec 549 1 550
spec 548 172 551
subst 473 484 474 545 552
subst 473 474 468 481 553
* 172 138
* 471 6
= 556 546
= 6 1
+ 1 51
spec 15 1 277
spec 14 51 560
+ 5 51
= 1 562
= 562 1
+ 1 0
s 565
+ 5 0
s 567
= 568 138
add0 1
law 570
refl 566
law 572
subst 569 565 1 571 573
addS 1 0
law 575
subst 564 566 138 574 576
refl 559
law 578
subst 563 559 138 577 579
subst 558 559 172 561 580
refl 555
law 582
subst 557 138 172 581 583
* 1 6
= 195 585
refl 355
law 587
subst 586 138 172 581 588
subst 360 555 470 584 589
subst 360 470 468 554 590
subst 469 355 468 591 588
+ 51 422
+ 593 459
+ 51 192
+ 595 463
= 596 1
+ 422 459
+ 51 598
+ 192 463
+ 51 600
= 601 172
= 600 1
+ 422 1
+ 1 604
+ 192 5
+ 5 606
= 607 8
= 201 496
spec 15 422 277
spec 609 1 610
refl 605
law 612
subst 608 604 466 611 613
+ 192 8
+ 5 201
= 615 616
+ 397 8
+ 5 398
= 618 619
all 620
spec 34 422 277
spec 621 1 622
spec 617 1 623
subst 603 605 467 614 624
refl 599
law 626
subst 602 598 467 625 627
+ 595 1
+ 51 201
= 629 630
spec 478 422 479
spec 631 459 632
subst 597 599 468 628 633
+ 1 463
= 464 635
= 193 1
+ 422 51
spec 609 51 610
+ 192 51
= 1 640
= 640 1
+ 422 0
s 643
+ 192 0
s 645
= 646 138
add0 422
law 648
refl 644
law 650
subst 647 643 422 649 651
addS 422 0
law 653
subst 642 644 458 652 654
refl 638
law 656
subst 641 638 458 655 657
subst 637 638 593 639 658
refl 460
law 660
subst 636 458 593 659 661
subst 465 594 468 634 662
subst 465 468 355 592 663
mp 461 462 664
intro 665
gen 666
mp 200 457 667
intro 668
imp 149 83
spec 186 1 277
spec 185 5 671
mp 670 672 277
mp 157 277 673
intro 674
dne 675
intro 676
gen 677
gen 678
mp 191 669 679
intro 680
= 1 5
imp 682 83
spec 160 1 277
spec 159 5 684
imp 115 83
= 8 106
imp 687 83
all 688
imp 689 83
imp 686 690
spec 151 5 277
spec 691 1 692
mp 145 693 277
mp 149 685 694
= 17 1
imp 696 115
spec 104 5 277
spec 697 1 698
refl 1
law 700
subst 682 1 5 277 701
mp 98 699 702
mp 102 277 703
intro 704
mp 683 695 705
intro 706
gen 707
gen 708
mp 187 681 709
intro 710
+ 166 0
= 712 0
spec 169 0 277
= 712 1
+ 0 0
add0 0
law 717
= 712 565
mul0 0
law 720
refl 712
law 722
subst 719 166 0 721 723
subst 715 716 0 718 724
mp 713 714 725
intro 726
mp 171 277 727
+ 51 0
= 729 173
spec 175 0 277
= 729 1
= 1 173
refl 173
law 734
subst 733 173 51 528 735
add0 51
law 737
subst 732 51 173 736 738
mp 730 731 739
intro 740
mp 177 728 741
intro 742
mp 180 711 743
intro 744
= 122 17
imp 746 83
all 747
imp 748 83
spec 134 5 277
= 286 17
imp 751 83
all 752
imp 753 83
= 286 5
imp 755 83
all 756
imp 757 83
imp 102 758
imp 754 759
+ 295 1
= 761 17
imp 762 83
all 763
imp 764 83
= 761 5
imp 766 83
all 767
imp 768 83
imp 102 769
imp 765 770
all 771
spec 119 6 277
spec 772 1 773
spec 760 5 774
imp 696 83
imp 776 758
imp 115 777
spec 160 5 277
spec 778 1 779
mp 102 780 277
mp 153 781 277
mp 157 775 782
mp 149 783 277
mp 749 750 784
intro 785
dne 786
intro 787
intro 788
gen 789
gen 790
mp 165 745 791
intro 792
spec 143 1 277
mp 137 794 277
= 761 106
imp 796 83
all 797
imp 798 83
spec 797 1 277
+ 295 5
= 801 1
+ 106 5
= 1 106
+ 294 17
= 1 805
refl 803
law 807
subst 806 803 17 277 808
refl 17
law 810
subst 804 17 803 809 811
+ 294 1
= 801 813
= 1 17
refl 5
law 816
subst 815 5 138 277 817
+ 1 106
+ 51 819
+ 106 138
+ 294 6
= 1 822
= 822 1
+ 106 172
+ 294 471
= 826 1
+ 51 107
+ 294 5
+ 51 829
= 830 172
+ 1 294
= 813 832
spec 15 106 277
spec 833 1 834
refl 828
law 836
subst 831 107 819 835 837
+ 294 172
+ 51 813
= 839 840
v n5
+ 842 8
+ 842 1
+ 5 844
= 843 845
all 846
spec 34 106 277
spec 847 51 848
spec 841 1 849
subst 827 828 820 838 850
= 822 813
refl 821
law 853
subst 852 138 172 581 854
subst 824 825 820 851 855
subst 823 821 820 856 854
+ 51 106
+ 858 1
+ 51 294
+ 860 5
= 861 1
+ 860 1
= 863 840
spec 478 106 479
spec 864 1 865
subst 862 828 820 838 866
= 801 13
= 295 1
+ 106 51
spec 833 51 834
+ 294 51
= 1 872
= 872 1
+ 106 0
s 875
+ 294 0
s 877
= 878 138
add0 106
law 880
refl 876
law 882
subst 879 875 106 881 883
addS 106 0
law 885
subst 874 876 221 884 886
refl 870
law 888
subst 873 870 221 887 889
subst 869 870 858 871 890
refl 286
law 892
subst 868 221 858 891 893
subst 802 859 820 867 894
subst 802 820 821 857 895
subst 814 138 5 818 896
subst 802 803 17 812 897
mp 751 800 898
intro 899
mp 799 277 900
intro 901
gen 902
mp 141 795 903
intro 904
dne 905
mp 754 277 906
intro 907
= 106 1
= 106 107
subst 682 1 0 277 701
= 1 875
+ 17 0
add0 17
law 914
refl 913
law 916
subst 912 913 17 915 917
subst 910 0 1 911 918
subst 909 25 5 277 919
mp 37 277 920
intro 921
dne 922
mp 754 277 923
intro 924
mp 137 908 925
intro 926
dne 927
mp 754 277 928
intro 929
gen 930
mp 101 277 931
intro 932
dne 933
intro 934
intro 935
gen 936
gen 937
mp 161 793 938
intro 939
= 8 121
imp 941 83
all 942
imp 943 83
imp 188 944
all 945
imp 151 946
all 947
imp 91 83
= 8 0
imp 950 83
all 951
imp 952 83
imp 949 953
all 954
ind 151
spec 91 1 277
mp 91 277 957
intro 958
dne 959
intro 960
gen 961
mp 955 956 962
= 25 221
imp 964 83
all 965
imp 966 83
= 8 295
imp 968 83
all 969
imp 970 83
spec 128 1 277
spec 127 17 972
= 813 5
imp 974 83
all 975
imp 976 83
imp 977 83
= 8 294
imp 979 83
all 980
imp 981 83
imp 978 982
spec 983 1 277
= 761 6
imp 985 83
all 986
imp 987 83
imp 977 988
spec 128 17 277
spec 989 1 990
mp 115 991 277
subst 769 138 5 818 992
mp 754 277 993
intro 994
mp 686 984 995
mp 690 973 996
subst 971 138 5 818 997
mp 967 277 998
intro 999
gen 1000
mp 141 795 1001
intro 1002
dne 1003
mp 944 277 1004
intro 1005
spec 91 6 277
subst 373 0 1 911 1007
mp 944 277 1008
intro 1009
mp 137 1006 1010
intro 1011
dne 1012
intro 1013
gen 1014
intro 1015
gen 1016
mp 948 963 1017
mp 152 940 1018
intro 1019
= 138 0
imp 1021 83
= 6 138
imp 1023 83
all 1024
imp 1025 83
imp 1022 1026
imp 143 1027
all 1028
= 0 0
imp 1030 83
= 0 138
imp 1032 83
all 1033
imp 1034 83
imp 1031 1035
ind 143
refl 0
law 1038
mp 1030 277 1039
intro 1040
dne 1041
intro 1042
mp 1036 1037 1043
= 138 138
spec 1024 1 277
refl 138
law 1047
mp 1045 1046 1048
intro 1049
intro 1050
intro 1051
gen 1052
mp 1029 1044 1053
mp 144 1020 1054
intro 1055
nz 1
law 1057
+ 5 138
= 1059 567
+ 1 6
= 1061 565
= 6 0
imp 1062 1063
+ 1 121
= 1065 13
= 121 5
imp 1066 1067
all 1068
spec 46 138 277
spec 1069 0 1070
spec 1064 5 1071
+ 17 6
= 1073 1
+ 121 5
= 1075 1
= 1 913
add0 5
law 1078
refl 567
law 1080
subst 1077 567 5 1079 1081
subst 1076 5 567 1082 277
+ 51 13
= 1 1075
+ 51 17
+ 1086 5
= 1087 1
+ 51 18
= 1089 172
= 25 42
spec 15 5 277
spec 1091 1 1092
refl 476
law 1094
subst 1090 8 13 1093 1095
+ 1086 1
+ 51 25
= 1097 1098
spec 478 5 479
spec 1099 1 1100
subst 1088 476 1084 1096 1101
= 1075 13
= 121 1
spec 1091 51 1092
+ 17 51
= 1 1106
= 1106 1
s 913
= 1109 138
refl 568
law 1111
subst 1110 567 5 1079 1112
addS 5 0
law 1114
subst 1108 568 6 1113 1115
refl 562
law 1117
subst 1107 562 6 1116 1118
subst 1104 562 471 1105 1119
refl 7
law 1121
subst 1103 6 471 1120 1122
subst 1076 475 1084 1102 1123
subst 1085 7 1084 1124 1122
+ 5 172
+ 17 471
= 1127 1
+ 17 172
= 1129 1098
+ 106 8
+ 5 107
= 1131 1132
all 1133
spec 34 5 277
spec 1134 51 1135
spec 1130 1 1136
subst 1128 476 1084 1096 1137
= 1073 25
refl 1059
law 1140
subst 1139 138 172 581 1141
subst 1074 1126 1084 1138 1142
subst 1074 1084 7 1125 1143
subst 1074 7 567 1083 1144
mp 1060 1072 1145
mp 1021 1058 1146
mp 83 277 1147
intro 1148
gen 1149
mp 132 277 1150
intro 1151
dne 1152
intro 1153
gen 1154
mp 135 1056 1155
intro 1156
= 286 121
imp 1158 83
all 1159
imp 1160 83
spec 1159 1 277
+ 221 5
= 1163 138
= 1 803
refl 25
law 1166
subst 1165 25 5 277 1167
subst 815 5 25 1168 817
= 1163 1
+ 51 42
s 25
s 803
= 1 1173
= 1173 1
+ 42 51
+ 5 106
+ 1177 51
= 1178 1
+ 1 1086
= 1126 476
spec 34 1 277
spec 33 51 1182
spec 1181 17 1183
+ 1 1106
+ 5 870
= 1186 8
= 107 819
spec 15 17 277
spec 1188 51 1189
refl 1185
law 1191
subst 1187 1106 1086 1190 1192
+ 1177 1
= 1194 1132
spec 23 1 277
spec 22 17 1196
spec 1195 51 1197
subst 1179 1185 1180 1193 1198
subst 1179 1180 1171 1184 1199
s 42
= 1 1178
+ 42 0
s 1203
+ 1177 0
s 1205
= 1206 138
add0 42
law 1208
refl 1204
law 1210
subst 1207 1203 42 1209 1211
addS 42 0
law 1213
subst 1179 1204 1201 1212 1214
refl 1176
law 1216
subst 1202 1176 1201 1215 1217
= 1173 138
spec 1188 1 1189
refl 1172
law 1221
subst 1219 25 42 1220 1222
subst 1175 1201 1176 1218 1223
subst 1175 1176 1171 1200 1224
subst 1174 1172 1171 1225 1222
+ 858 5
= 1227 1
+ 51 803
= 1229 172
refl 1098
law 1231
subst 1230 25 42 1220 1232
= 859 828
spec 478 17 479
spec 1234 1 1235
subst 1228 1098 1171 1233 1236
= 1163 13
= 221 1
= 1 870
= 870 1
= 876 138
refl 1109
law 1243
subst 1242 913 17 915 1244
addS 17 0
law 1246
subst 1241 1109 121 1245 1247
refl 1106
law 1249
subst 1240 1106 121 1248 1250
subst 1239 1106 1086 1190 1251
refl 122
law 1253
subst 1238 121 1086 1252 1254
subst 1170 1097 1171 1237 1255
subst 1170 1171 1172 1226 1256
subst 1164 25 5 1169 1257
mp 123 1162 1258
intro 1259
mp 1161 277 1260
intro 1261
gen 1262
mp 101 277 1263
intro 1264
dne 1265
intro 1266
gen 1267
gen 1268
mp 129 1157 1269
intro 1270
= 813 17
imp 1272 83
all 1273
imp 1274 83
= 844 106
imp 1276 83
all 1277
imp 1278 83
+ 294 8
= 1280 17
spec 1277 8 277
+ 842 18
= 1283 1
= 1 829
refl 107
law 1286
subst 1285 107 17 277 1287
subst 804 17 107 1288 811
= 1283 13
= 1 294
+ 842 17
= 1 1292
refl 829
law 1294
subst 1293 829 106 277 1295
refl 106
law 1297
subst 1291 106 829 1296 1298
+ 5 294
+ 1 1300
+ 829 1
+ 1292 5
= 1 1303
= 1303 1
+ 1300 1
+ 17 842
+ 1307 5
= 1308 1
+ 5 832
spec 1134 1 1135
spec 32 294 1311
+ 5 813
+ 842 5
+ 17 1314
= 1315 25
+ 1 842
= 844 1317
spec 15 294 277
spec 1318 1 1319
refl 1313
law 1321
subst 1316 813 832 1320 1322
+ 1307 1
+ 17 844
= 1324 1325
+ 803 1
= 1327 1131
all 1328
spec 23 5 277
spec 1329 294 1330
spec 1326 1 1331
subst 1309 1313 1310 1323 1332
subst 1309 1310 1301 1312 1333
= 1303 13
spec 1318 5 1319
refl 1302
law 1337
subst 1335 829 1300 1336 1338
subst 1305 1306 1301 1334 1339
subst 1304 1302 1301 1340 1338
+ 294 13
+ 5 17
+ 842 1343
= 1344 1
+ 1 829
+ 5 1292
= 1347 8
refl 1346
law 1349
subst 1348 829 1300 1336 1350
v n6
+ 1352 8
+ 1352 1
+ 5 1354
= 1353 1355
all 1356
spec 34 294 277
spec 1357 1 1358
spec 846 5 1359
subst 1345 1346 1301 1351 1360
= 1283 844
refl 1280
law 1363
subst 1362 8 13 1093 1364
subst 1284 1342 1301 1361 1365
subst 1284 1301 1302 1341 1366
subst 1290 829 106 1299 1367
subst 1284 107 17 1289 1368
mp 1281 1282 1369
intro 1370
mp 1279 277 1371
intro 1372
gen 1373
mp 110 277 1374
intro 1375
dne 1376
mp 1275 277 1377
intro 1378
gen 1379
mp 110 277 1380
intro 1381
dne 1382
intro 1383
intro 1384
gen 1385
gen 1386
gen 1387
mp 120 1271 1388
intro 1389
= 567 1
spec 100 0 277
= 913 1
subst 1393 5 1 277 1079
mp 1391 1392 1394
intro 1395
intro 1396
gen 1397
gen 1398
mp 105 1390 1399
intro 1400
= 559 138
spec 94 51 277
= 1 6
subst 1404 138 172 581 1048
subst 564 172 138 1405 561
mp 1402 1403 1406
intro 1407
gen 1408
mp 97 1401 1409
intro 1410
spec 89 1 277
spec 3 1 277
mp 3 1412 1413
intro 1414
gen 1415
mp 92 1411 1416
intro 1417
= 565 1
spec 84 0 277
mp 1419 1420 571
intro 1421
gen 1422
mp 87 1418 1423
intro 1424
+ 106 17
* 1426 5
= 1427 1
* 1 18
* 5 1426
= 1430 1
* 1 17
+ 1432 64
* 5 106
* 5 17
+ 1434 1435
= 1436 1
+ 70 64
* 106 5
+ 1439 1435
+ 1439 1
= 1440 1441
spec 66 1 277
spec 65 5 1443
refl 1438
law 1445
subst 1442 64 59 1444 1446
+ 1 1435
= 1436 1448
spec 65 17 1443
refl 1433
law 1451
subst 1449 1432 70 1450 1452
subst 1437 1438 77 1447 1453
* 5 107
+ 1434 59
= 1455 1456
spec 73 17 505
spec 1457 5 1458
subst 1431 1433 77 1454 1459
* 1426 1
* 1 1426
= 1461 1462
spec 66 18 277
spec 1463 1 1464
subst 1428 1429 77 1460 1465
gen 1466
gen 1467
gen 1468
mp 81 1425 1469
intro 1470
* 17 1059
* 17 138
+ 69 1473
= 1472 1474
imp 72 1475
all 1476
* 5 565
* 5 0
+ 59 1479
= 1478 1480
ind 72
* 17 567
= 1483 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 1487 1488
* 17 0
= 1 1490
mul0 5
law 1492
refl 1479
law 1494
subst 1491 1479 0 1493 1495
refl 1486
law 1497
subst 1489 0 1479 1496 1498
= 1 1487
add0 59
law 1501
subst 1500 1486 59 1502 1498
subst 1485 1486 1480 1499 1503
= 1483 70
refl 1478
law 1506
subst 1505 565 1 571 1507
subst 1484 59 1480 1504 1508
mp 1481 1482 1509
* 106 1073
= 1511 1
* 17 9
s 18
* 106 1514
= 1515 1
+ 68 17
* 106 18
+ 1518 106
= 1519 1
+ 71 17
* 106 17
+ 1522 1439
+ 1523 106
= 1524 1
+ 70 17
+ 69 1526
+ 1439 106
+ 1522 1528
+ 1522 1
= 1529 1530
* 106 6
= 1 1532
mulS 17 1
law 1534
refl 1473
law 1536
subst 1533 1473 1526 1535 1537
refl 1527
law 1539
subst 1531 1526 1473 1538 1540
+ 1523 1
+ 1522 1441
= 1542 1543
* 294 106
+ 1545 5
+ 1546 1
+ 1545 8
= 1547 1548
all 1549
spec 23 69 277
spec 1550 70 1551
spec 1544 17 1552
subst 1525 1527 1474 1541 1553
= 1519 819
refl 1517
law 1556
subst 1555 68 71 277 1557
subst 1520 1521 1474 1554 1558
mulS 17 8
law 1560
subst 1516 1517 1474 1559 1561
* 106 1
= 1511 1563
addS 5 1
law 1565
refl 1472
law 1567
subst 1564 1059 9 1566 1568
subst 1512 1513 1474 1562 1569
intro 1570
gen 1571
mp 1477 1510 1572
gen 1573
gen 1574
mp 75 1471 1575
intro 1576
* 5 138
* 138 5
= 1578 1579
imp 65 1580
all 1581
* 1 0
= 1583 48
ind 65
= 1479 1
* 0 5
= 1 1587
spec 49 1 277
refl 48
law 1590
subst 1588 48 0 1589 1591
mul0 1
law 1593
subst 1586 0 48 1592 1594
mp 1584 1585 1595
* 17 6
= 1597 1
+ 59 5
+ 69 17
= 1600 1
+ 64 5
* 6 17
= 1 1603
spec 62 1 277
spec 61 5 1605
refl 1579
law 1607
subst 1604 1579 1602 1606 1608
= 1600 42
refl 1599
law 1611
subst 1610 59 64 277 1612
subst 1601 1602 1579 1609 1613
mulS 5 1
law 1615
subst 1598 1599 1579 1614 1616
intro 1617
gen 1618
mp 1582 1596 1619
gen 1620
mp 67 1577 1621
intro 1622
* 6 138
+ 1578 138
= 1624 1625
imp 61 1626
all 1627
* 138 0
+ 1583 0
= 1629 1630
ind 61
* 6 0
= 1633 1
= 0 1
+ 1479 0
= 1 1636
add0 1583
law 1638
refl 1630
law 1640
subst 1637 1630 1583 1639 1641
= 1 1479
refl 1583
law 1644
subst 1643 1583 0 1594 1645
subst 1635 1583 1630 1642 1646
mul0 138
law 1648
subst 1634 0 1630 1647 1649
mp 1631 1632 1650
* 121 6
= 1652 1
+ 58 6
* 121 5
+ 1655 121
= 1656 1
+ 60 6
+ 69 5
+ 1659 121
= 1660 1
+ 60 5
s 1662
+ 1659 17
s 1664
= 1665 1
+ 1599 1
s 1667
+ 1600 5
s 1669
= 1670 1
+ 1599 138
+ 1600 6
= 1673 1061
= 1 1597
refl 1578
law 1676
subst 1675 1578 1599 1616 1677
refl 1672
law 1679
subst 1674 1599 1578 1678 1680
= 1 1673
addS 1599 1
law 1683
subst 1682 1672 1668 1684 1680
subst 1671 1672 1625 1681 1685
= 1665 138
+ 1659 1
+ 1488 5
= 1688 1689
+ 1522 5
+ 1691 1
+ 1530 5
= 1692 1693
all 1694
spec 29 59 277
spec 1695 1 1696
spec 1690 5 1697
refl 1663
law 1699
subst 1687 1662 1667 1698 1700
subst 1666 1668 1625 1686 1701
addS 60 5
law 1703
subst 1661 1663 1625 1702 1704
= 1656 1065
refl 1654
law 1707
subst 1706 58 60 277 1708
subst 1657 1658 1625 1705 1709
mulS 6 1
law 1711
subst 1653 1654 1625 1710 1712
intro 1713
gen 1714
mp 1628 1651 1715
gen 1716
mp 63 1623 1717
intro 1718
* 51 138
= 1720 138
imp 56 1721
all 1722
* 51 0
= 1724 0
ind 56
mul0 51
law 1727
mp 1725 1726 1728
* 51 6
= 1730 1
+ 55 51
+ 516 51
= 1733 1
+ 55 0
s 1735
+ 516 0
s 1737
= 1738 1
s 55
s 516
= 1741 138
refl 1740
law 1743
subst 1742 55 1 277 1744
= 1738 138
add0 55
law 1747
refl 1736
law 1749
subst 1746 1735 55 1748 1750
subst 1739 1740 138 1745 1751
addS 55 0
law 1753
subst 1734 1736 138 1752 1754
mulS 51 1
law 1756
subst 1731 1732 138 1755 1757
intro 1758
gen 1759
mp 1723 1729 1760
mp 57 1719 1761
intro 1762
= 494 1
+ 1583 1
+ 1479 5
= 1766 1
= 1766 13
refl 1765
law 1769
subst 1768 1583 0 1594 1770
subst 1767 2 1 1413 1771
mulS 1 0
law 1773
subst 1764 1765 1 1772 1774
gen 1775
mp 54 1763 1776
intro 1777
* 0 138
= 1779 0
imp 49 1780
all 1781
= 166 0
ind 49
mp 1783 1784 721
* 0 6
= 1786 1
+ 48 0
+ 1587 0
= 1789 1
add0 48
law 1791
subst 1790 48 0 277 1792
mulS 0 1
law 1794
subst 1787 1788 0 1793 1795
intro 1796
gen 1797
mp 1782 1785 1798
mp 50 1778 1799
intro 1800
= 107 25
= 106 17
imp 1802 1803
= 813 8
= 294 5
imp 1805 1806
all 1807
spec 40 17 277
spec 1808 5 1809
spec 1804 1 1810
= 803 1
= 1177 1
spec 14 5 560
subst 1813 13 8 1814 277
subst 1812 42 8 1815 1220
mp 36 1811 1816
intro 1817
gen 1818
gen 1819
gen 1820
mp 47 1801 1821
intro 1822
+ 17 138
= 1824 1059
imp 1825 37
imp 38 1826
all 1827
= 567 565
imp 1829 98
ind 38
subst 1393 565 1 571 277
subst 696 567 1 1832 1082
intro 1833
mp 1830 1831 1834
= 1172 9
inj 25 8
law 1837
+ 106 6
= 1839 1
subst 1840 1059 9 1566 277
= 1 1839
addS 17 1
law 1843
refl 1824
law 1845
subst 1842 1824 1172 1844 1846
subst 1175 1824 9 1841 1847
mp 1836 1838 1848
mp 36 277 1849
intro 1850
intro 1851
gen 1852
mp 1828 1835 1853
gen 1854
gen 1855
mp 41 1823 1856
intro 1857
+ 106 18
= 1859 1
+ 1426 5
= 1861 1
+ 1343 1
+ 17 106
+ 1864 1
+ 17 107
= 1865 1866
spec 1329 17 1330
spec 1867 1 1868
= 1861 13
spec 1188 5 1189
refl 19
law 1872
subst 1870 18 1343 1871 1873
subst 1862 1863 31 1869 1874
= 1 1861
+ 1426 1
+ 106 25
= 1877 1878
= 1302 1280
all 1880
spec 23 17 277
spec 1881 5 1882
spec 1879 1 1883
subst 1876 19 20 1884 1873
subst 1860 19 31 1875 1885
gen 1886
gen 1887
gen 1888
mp 35 1858 1889
intro 1890
+ 17 13
+ 803 17
= 1 1893
spec 1881 1 1882
spec 1328 5 1895
refl 26
law 1897
subst 1894 26 1892 1896 1898
= 1859 107
refl 20
law 1901
subst 1900 8 13 1093 1902
subst 1860 1892 26 1899 1903
subst 1862 20 26 1904 1884
gen 1905
gen 1906
gen 1907
mp 30 1891 1908
intro 1909
+ 18 138
+ 17 1059
= 1911 1912
imp 21 1913
all 1914
+ 8 0
+ 5 565
= 1916 1917
ind 21
+ 18 0
= 1920 1
= 18 25
= 1 567
refl 565
law 1924
subst 1923 565 1 571 1925
refl 8
law 1927
subst 1922 1 565 1926 1928
add0 8
law 1930
subst 1921 8 1917 1929 1931
mp 1918 1919 1932
+ 1426 6
= 1934 1
s 19
s 1861
= 1937 1
s 20
s 1859
= 1940 1
+ 17 9
+ 106 1514
= 1943 107
= 1 1073
subst 1945 1059 9 1566 1141
refl 1942
law 1947
subst 1944 9 1059 1946 1948
= 1 1943
addS 17 8
law 1951
subst 1950 1942 1939 1952 1948
subst 1941 1942 1912 1949 1953
= 1937 138
refl 1936
law 1956
subst 1955 19 20 277 1957
subst 1938 1939 1912 1954 1958
addS 18 1
law 1960
subst 1935 1936 1912 1959 1961
intro 1962
gen 1963
mp 1915 1933 1964
gen 1965
gen 1966
mp 24 1910 1967
intro 1968
+ 138 5
= 1059 1970
imp 14 1971
all 1972
= 565 2
ind 14
+ 0 5
= 1 1976
refl 2
law 1978
subst 1977 2 1 1413 1979
subst 1391 1 2 1980 571
mp 1974 1975 1981
= 1514 1
s 13
+ 6 17
= 1 1985
spec 11 1 277
spec 10 5 1987
refl 1970
law 1989
subst 1986 1970 1984 1988 1990
= 1514 138
refl 9
law 1993
subst 1992 8 13 277 1994
subst 1983 1984 1970 1991 1995
subst 1074 9 1970 1996 1566
intro 1997
gen 1998
mp 1973 1982 1999
gen 2000
mp 16 1969 2001
intro 2002
+ 6 138
s 1059
= 2004 2005
imp 10 2006
all 2007
+ 138 0
= 2009 566
ind 10
+ 6 0
= 2012 1
subst 1023 1 565 1926 1048
add0 138
law 2015
subst 2013 138 566 2014 2016
mp 2010 2011 2017
+ 121 6
= 2019 1
s 7
s 1075
= 2022 1
s 9
s 1514
= 2025 138
refl 2024
law 2027
subst 2026 9 1059 1946 2028
= 2022 138
refl 2021
law 2031
subst 2030 7 9 277 2032
subst 2023 2024 2005 2029 2033
addS 6 1
law 2035
subst 2020 2021 2005 2034 2036
intro 2037
gen 2038
mp 2008 2018 2039
gen 2040
mp 12 2003 2041
intro 2042
+ 0 138
= 2044 138
imp 3 2045
all 2046
= 716 0
ind 3
mp 2048 2049 718
+ 0 6
= 2051 1
s 2
s 1976
= 2054 138
refl 2053
law 2056
subst 2055 2 1 277 2057
addS 0 1
law 2059
subst 2052 2053 138 2058 2060
intro 2061
gen 2062
mp 2047 2050 2063
mp 4 2043 2064"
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
    (∀ n0 : Nat, ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((n1 * n1) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, ((∃ n2 : Nat, (((n1 * n1) + n2) = n0)) ∧ (∃ n2 : Nat, (((Nat.succ n0) + n2) = ((Nat.succ n1) * (Nat.succ n1))))))) :=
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
