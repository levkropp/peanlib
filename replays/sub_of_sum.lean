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
v n0
+ 0 1
v n2
= 2 3
+ 3 1
v n3
= 5 6
bot
imp 7 8
all 9
imp 10 8
imp 11 4
+ 6 1
= 13 3
imp 14 8
all 15
imp 16 8
z
= 1 18
imp 17 19
imp 20 8
imp 12 21
imp 22 8
imp 4 23
all 24
all 25
all 26"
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
s 17
+ 113 1
= 114 6
imp 115 89
all 116
imp 117 89
imp 103 118
all 119
all 120
= 7 5
imp 122 89
all 123
imp 124 89
imp 125 89
all 126
= 1 0
imp 128 89
s 1
= 5 130
imp 131 89
all 132
imp 133 89
imp 129 134
all 135
imp 103 89
= 8 17
imp 138 89
all 139
imp 140 89
imp 137 141
all 142
all 143
= 5 1
imp 145 89
= 114 5
imp 147 89
all 148
imp 149 89
imp 146 150
imp 103 151
all 152
all 153
imp 141 145
imp 103 155
all 156
all 157
= 25 94
imp 159 89
all 160
imp 161 89
imp 162 138
imp 99 128
imp 164 89
imp 163 165
imp 166 89
imp 167 89
all 168
imp 169 89
all 170
all 171
v n4
= 95 173
imp 174 89
all 175
imp 176 89
imp 177 159
+ 173 1
= 179 94
imp 180 89
all 181
imp 182 89
imp 183 128
imp 184 89
imp 178 185
imp 186 89
imp 187 89
all 188
v n5
= 25 190
imp 191 89
all 192
imp 193 89
= 8 173
imp 194 195
+ 190 1
= 197 17
imp 198 89
all 199
imp 200 89
imp 201 128
imp 202 89
imp 196 203
imp 204 89
imp 205 89
all 206
imp 207 89
hyp
spec 171 17 209
spec 208 5 210
= 18 94
imp 177 212
= 5 0
imp 183 214
imp 215 89
imp 213 216
imp 217 89
= 179 190
imp 219 89
all 220
imp 221 89
imp 222 174
= 197 173
imp 224 89
all 225
imp 226 89
imp 227 128
imp 228 89
imp 223 229
imp 230 89
= 25 18
= 13 42
= 5 17
imp 233 234
spec 46 1 209
spec 45 5 236
spec 235 17 237
+ 94 5
= 239 1
+ 94 17
= 1 241
refl 18
law 243
subst 242 18 94 209 244
mp 178 209 209
intro 246
intro 247
mp 186 209 248
intro 249
dne 250
spec 175 5 209
mp 212 252 209
intro 253
mp 177 251 254
subst 240 94 18 245 255
mp 232 238 256
subst 231 1 5 257 209
mp 218 209 258
intro 259
gen 260
mp 189 211 261
intro 262
dne 263
intro 264
gen 265
gen 266
gen 267
intro 268
imp 107 89
= 8 94
imp 271 89
all 272
imp 273 89
imp 270 274
spec 143 5 209
spec 275 1 276
mp 137 277 209
imp 189 89
spec 188 1 209
intro 209
mp 163 209 281
mp 99 209 209
intro 283
dne 284
intro 285
mp 164 282 286
intro 287
mp 167 280 288
intro 289
mp 279 209 290
intro 291
gen 292
mp 140 278 293
intro 294
dne 295
mp 170 209 296
intro 297
+ 1 0
= 299 5
imp 141 300
= 0 0
imp 103 302
imp 303 89
imp 301 304
imp 305 89
spec 168 0 209
+ 5 0
= 308 1
spec 157 1 209
spec 156 5 310
mp 141 311 209
mp 103 312 209
add0 1
law 314
subst 309 1 5 313 315
intro 316
mp 301 209 317
refl 0
law 319
intro 320
mp 303 318 321
intro 322
mp 306 307 323
intro 324
mp 170 209 325
intro 326
mp 137 298 327
intro 328
dne 329
gen 330
gen 331
mp 172 269 332
intro 333
= 114 17
imp 335 89
all 336
imp 337 89
spec 126 5 209
s 94
+ 340 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 5
imp 346 89
all 347
imp 348 89
imp 103 349
imp 345 350
s 173
+ 352 1
= 353 17
imp 354 89
all 355
imp 356 89
= 353 5
imp 358 89
all 359
imp 360 89
imp 103 361
imp 357 362
all 363
spec 111 6 209
spec 364 1 365
spec 351 5 366
= 17 1
imp 368 89
imp 369 349
imp 107 370
spec 153 5 209
spec 371 1 372
mp 103 373 209
mp 146 374 209
mp 150 367 375
mp 141 376 209
mp 338 339 377
intro 378
dne 379
intro 380
intro 381
gen 382
gen 383
mp 158 334 384
intro 385
spec 135 1 209
mp 129 387 209
= 353 94
imp 389 89
all 390
imp 391 89
spec 390 1 209
+ 352 5
= 394 1
= 1 94
+ 173 17
= 1 397
refl 239
law 399
subst 398 239 17 209 400
refl 17
law 402
subst 396 17 239 401 403
= 394 179
= 1 17
refl 5
law 407
subst 406 5 130 209 408
+ 1 94
+ 51 410
+ 94 130
+ 173 6
= 1 413
= 413 1
+ 51 1
+ 94 416
+ 51 5
+ 173 418
= 419 1
+ 51 95
+ 173 5
+ 51 422
= 423 416
+ 1 173
= 179 425
spec 15 94 209
spec 426 1 427
refl 421
law 429
subst 424 95 410 428 430
+ 173 416
+ 51 179
= 432 433
+ 190 8
+ 5 197
= 435 436
all 437
spec 34 94 209
spec 438 51 439
spec 434 1 440
subst 420 421 411 431 441
= 413 179
= 6 1
+ 1 51
spec 15 1 209
spec 14 51 446
+ 5 51
= 1 448
= 448 1
s 299
s 308
= 452 130
refl 451
law 454
subst 453 299 1 315 455
addS 1 0
law 457
subst 450 451 130 456 458
refl 445
law 460
subst 449 445 130 459 461
subst 444 445 416 447 462
refl 412
law 464
subst 443 130 416 463 465
subst 415 417 411 442 466
subst 414 412 411 467 465
+ 51 94
+ 469 1
+ 51 173
+ 471 5
= 472 1
+ 471 1
= 474 433
+ 418 1
+ 51 8
= 476 477
all 478
spec 23 51 209
spec 479 94 480
spec 475 1 481
subst 473 421 411 431 482
= 394 13
= 352 1
+ 94 51
spec 426 51 427
+ 173 51
= 1 488
= 488 1
+ 94 0
s 491
+ 173 0
s 493
= 494 130
add0 94
law 496
refl 492
law 498
subst 495 491 94 497 499
addS 94 0
law 501
subst 490 492 340 500 502
refl 486
law 504
subst 489 486 340 503 505
subst 485 486 469 487 506
refl 341
law 508
subst 484 340 469 507 509
subst 395 470 411 483 510
subst 395 411 412 468 511
subst 405 130 5 409 512
subst 395 239 17 404 513
mp 342 393 514
intro 515
mp 392 209 516
intro 517
gen 518
mp 133 388 519
intro 520
dne 521
mp 345 209 522
intro 523
= 94 1
= 94 95
= 1 5
refl 1
law 528
subst 527 1 0 209 529
= 1 491
+ 17 0
add0 17
law 533
refl 532
law 535
subst 531 532 17 534 536
subst 526 0 1 530 537
subst 525 25 5 209 538
mp 37 209 539
intro 540
dne 541
mp 345 209 542
intro 543
mp 129 524 544
intro 545
dne 546
mp 345 209 547
intro 548
gen 549
mp 102 209 550
intro 551
dne 552
intro 553
intro 554
gen 555
gen 556
mp 154 386 557
intro 558
imp 150 89
= 8 113
imp 561 89
all 562
imp 563 89
imp 560 564
all 565
imp 143 566
all 567
imp 92 89
= 8 0
imp 570 89
all 571
imp 572 89
imp 569 573
all 574
ind 143
spec 92 1 209
mp 92 209 577
intro 578
dne 579
intro 580
gen 581
mp 575 576 582
= 25 340
imp 584 89
all 585
imp 586 89
= 8 352
imp 588 89
all 589
imp 590 89
spec 120 1 209
spec 119 17 592
= 179 5
imp 594 89
all 595
imp 596 89
imp 597 89
imp 195 89
all 599
imp 600 89
imp 598 601
spec 602 1 209
= 353 6
imp 604 89
all 605
imp 606 89
imp 597 607
spec 120 17 209
spec 608 1 609
mp 107 610 209
subst 361 130 5 409 611
mp 345 209 612
intro 613
mp 270 603 614
mp 274 593 615
subst 591 130 5 409 616
mp 587 209 617
intro 618
gen 619
mp 133 388 620
intro 621
dne 622
mp 564 209 623
intro 624
= 8 340
imp 626 89
all 627
imp 628 89
spec 92 6 209
subst 629 0 1 530 630
mp 564 209 631
intro 632
mp 129 625 633
intro 634
dne 635
intro 636
gen 637
intro 638
gen 639
mp 568 583 640
mp 144 559 641
intro 642
= 130 0
imp 644 89
= 6 130
imp 646 89
all 647
imp 648 89
imp 645 649
imp 135 650
all 651
imp 302 89
= 0 130
imp 654 89
all 655
imp 656 89
imp 653 657
ind 135
mp 302 209 320
intro 660
dne 661
intro 662
mp 658 659 663
= 130 130
spec 647 1 209
refl 130
law 667
mp 665 666 668
intro 669
intro 670
intro 671
gen 672
mp 652 664 673
mp 136 643 674
intro 675
nz 1
law 677
+ 5 130
= 679 308
+ 1 6
= 681 299
= 6 0
imp 682 683
+ 1 113
= 685 13
= 113 5
imp 686 687
all 688
spec 46 130 209
spec 689 0 690
spec 684 5 691
+ 17 6
= 693 1
+ 113 5
= 695 1
= 1 532
add0 5
law 698
refl 308
law 700
subst 697 308 5 699 701
subst 696 5 308 702 209
+ 51 13
= 1 695
+ 51 17
+ 706 5
= 707 1
+ 51 18
= 709 416
= 25 42
spec 15 5 209
spec 711 1 712
refl 477
law 714
subst 710 8 13 713 715
+ 706 1
+ 51 25
= 717 718
spec 479 5 480
spec 719 1 720
subst 708 477 704 716 721
= 695 13
= 113 1
spec 711 51 712
+ 17 51
= 1 726
= 726 1
s 532
= 729 130
refl 452
law 731
subst 730 308 5 699 732
addS 5 0
law 734
subst 728 452 6 733 735
refl 448
law 737
subst 727 448 6 736 738
subst 724 448 418 725 739
refl 7
law 741
subst 723 6 418 740 742
subst 696 476 704 722 743
subst 705 7 704 744 742
+ 5 416
+ 17 418
= 747 1
+ 17 416
= 749 718
+ 94 8
+ 5 95
= 751 752
all 753
spec 34 5 209
spec 754 51 755
spec 750 1 756
subst 748 477 704 716 757
= 693 25
refl 679
law 760
subst 759 130 416 463 761
subst 694 746 704 758 762
subst 694 704 7 745 763
subst 694 7 308 703 764
mp 680 692 765
mp 644 678 766
mp 89 209 767
intro 768
gen 769
mp 124 209 770
intro 771
dne 772
intro 773
gen 774
mp 127 676 775
intro 776
= 341 113
imp 778 89
all 779
imp 780 89
spec 779 1 209
+ 340 5
= 783 130
= 1 239
refl 25
law 786
subst 785 25 5 209 787
subst 406 5 25 788 408
= 783 1
+ 51 42
s 25
s 239
= 1 793
= 793 1
+ 42 51
+ 5 94
+ 797 51
= 798 1
+ 1 706
= 746 477
spec 34 1 209
spec 33 51 802
spec 801 17 803
+ 1 726
+ 5 486
= 806 8
= 95 410
spec 15 17 209
spec 808 51 809
refl 805
law 811
subst 807 726 706 810 812
+ 797 1
= 814 752
spec 23 1 209
spec 22 17 816
spec 815 51 817
subst 799 805 800 813 818
subst 799 800 791 804 819
s 42
= 1 798
+ 42 0
s 823
+ 797 0
s 825
= 826 130
add0 42
law 828
refl 824
law 830
subst 827 823 42 829 831
addS 42 0
law 833
subst 799 824 821 832 834
refl 796
law 836
subst 822 796 821 835 837
= 793 130
spec 808 1 809
refl 792
law 841
subst 839 25 42 840 842
subst 795 821 796 838 843
subst 795 796 791 820 844
subst 794 792 791 845 842
+ 469 5
= 847 1
+ 51 239
= 849 416
refl 718
law 851
subst 850 25 42 840 852
= 470 421
spec 479 17 480
spec 854 1 855
subst 848 718 791 853 856
= 783 13
= 340 1
= 1 486
= 486 1
= 492 130
refl 729
law 863
subst 862 532 17 534 864
addS 17 0
law 866
subst 861 729 113 865 867
refl 726
law 869
subst 860 726 113 868 870
subst 859 726 706 810 871
refl 114
law 873
subst 858 113 706 872 874
subst 790 717 791 857 875
subst 790 791 792 846 876
subst 784 25 5 789 877
mp 115 782 878
intro 879
mp 781 209 880
intro 881
gen 882
mp 102 209 883
intro 884
dne 885
intro 886
gen 887
gen 888
mp 121 777 889
intro 890
= 179 17
imp 892 89
all 893
imp 894 89
= 197 94
imp 896 89
all 897
imp 898 89
+ 173 8
= 900 17
spec 897 8 209
+ 190 18
= 903 1
= 1 422
refl 95
law 906
subst 905 95 17 209 907
subst 396 17 95 908 403
= 903 13
= 1 173
+ 190 17
= 1 912
refl 422
law 914
subst 913 422 94 209 915
refl 94
law 917
subst 911 94 422 916 918
+ 5 173
+ 1 920
+ 422 1
+ 912 5
= 1 923
= 923 1
+ 920 1
+ 17 190
+ 927 5
= 928 1
+ 5 425
spec 754 1 755
spec 32 173 931
+ 5 179
+ 190 5
+ 17 934
= 935 25
+ 1 190
= 197 937
spec 15 173 209
spec 938 1 939
refl 933
law 941
subst 936 179 425 940 942
+ 927 1
+ 17 197
= 944 945
+ 239 1
= 947 751
all 948
spec 23 5 209
spec 949 173 950
spec 946 1 951
subst 929 933 930 943 952
subst 929 930 921 932 953
= 923 13
spec 938 5 939
refl 922
law 957
subst 955 422 920 956 958
subst 925 926 921 954 959
subst 924 922 921 960 958
+ 173 13
+ 5 17
+ 190 963
= 964 1
+ 1 422
+ 5 912
= 967 8
refl 966
law 969
subst 968 422 920 956 970
v n6
+ 972 8
+ 972 1
+ 5 974
= 973 975
all 976
spec 34 173 209
spec 977 1 978
spec 437 5 979
subst 965 966 921 971 980
= 903 197
refl 900
law 983
subst 982 8 13 713 984
subst 904 962 921 981 985
subst 904 921 922 961 986
subst 910 422 94 919 987
subst 904 95 17 909 988
mp 901 902 989
intro 990
mp 899 209 991
intro 992
gen 993
mp 98 209 994
intro 995
dne 996
mp 895 209 997
intro 998
gen 999
mp 98 209 1000
intro 1001
dne 1002
intro 1003
intro 1004
gen 1005
gen 1006
gen 1007
mp 112 891 1008
intro 1009
spec 90 1 209
spec 3 1 209
mp 3 1011 1012
intro 1013
gen 1014
mp 93 1010 1015
intro 1016
* 69 130
* 5 130
* 17 1019
= 1018 1020
imp 84 1021
all 1022
* 59 0
* 1 0
* 5 1025
= 1024 1026
ind 84
* 69 0
= 1029 1
= 0 1
* 5 0
* 17 0
= 1033 70
= 1 1032
mul0 1
law 1036
refl 1025
law 1038
subst 1035 1025 0 1037 1039
refl 1032
law 1041
subst 1034 0 1025 1040 1042
= 1 1033
mul0 5
law 1045
subst 1044 1032 0 1046 1042
subst 1031 1032 1026 1043 1047
mul0 59
law 1049
subst 1030 0 1026 1048 1050
mp 1027 1028 1051
* 94 17
* 1053 6
= 1054 1
+ 82 69
* 1053 5
+ 1057 1053
= 1058 1
+ 83 69
* 94 69
+ 1061 1053
= 1062 1
+ 59 5
* 17 1064
+ 69 17
* 94 1066
* 94 1
= 1067 1068
* 17 6
= 1 1070
mulS 5 1
law 1072
refl 1019
law 1074
subst 1071 1019 1064 1073 1075
refl 1065
law 1077
subst 1069 1064 1019 1076 1078
= 1 1067
+ 69 1
* 94 1081
+ 1061 1068
= 1082 1083
* 173 8
* 173 5
* 173 1
+ 1086 1087
= 1085 1088
all 1089
spec 74 17 209
spec 1090 59 1091
spec 1084 5 1092
subst 1080 1065 1060 1093 1078
subst 1063 1065 1020 1079 1094
+ 1 1053
= 1058 1096
refl 1056
law 1098
subst 1097 82 83 209 1099
subst 1059 1060 1020 1095 1100
mulS 69 1
law 1102
subst 1055 1056 1020 1101 1103
intro 1104
gen 1105
mp 1023 1052 1106
gen 1107
gen 1108
mp 87 1017 1109
intro 1110
* 241 5
= 1112 1
* 1 18
* 5 241
= 1115 1
* 1 17
+ 1117 64
* 5 94
* 5 17
+ 1119 1120
= 1121 1
+ 70 64
* 94 5
+ 1124 1120
+ 1124 1
= 1125 1126
spec 66 1 209
spec 65 5 1128
refl 1123
law 1130
subst 1127 64 59 1129 1131
+ 1 1120
= 1121 1133
spec 65 17 1128
refl 1118
law 1136
subst 1134 1117 70 1135 1137
subst 1122 1123 77 1132 1138
* 5 95
+ 1119 59
= 1140 1141
spec 74 1 209
spec 73 17 1143
spec 1142 5 1144
subst 1116 1118 77 1139 1145
* 241 1
* 1 241
= 1147 1148
spec 66 18 209
spec 1149 1 1150
subst 1113 1114 77 1146 1151
gen 1152
gen 1153
gen 1154
mp 81 1111 1155
intro 1156
* 17 679
* 17 130
+ 69 1159
= 1158 1160
imp 72 1161
all 1162
* 5 299
+ 59 1032
= 1164 1165
ind 72
* 17 308
= 1168 1
= 69 1
+ 59 0
+ 69 0
= 1172 1081
refl 1171
law 1174
subst 1173 0 1032 1047 1175
= 1 1172
add0 59
law 1178
subst 1177 1171 59 1179 1175
subst 1170 1171 1165 1176 1180
= 1168 70
refl 1164
law 1183
subst 1182 299 1 315 1184
subst 1169 59 1165 1181 1185
mp 1166 1167 1186
* 94 693
= 1188 1
* 17 9
s 18
* 94 1191
= 1192 1
+ 68 17
* 94 18
+ 1195 94
= 1196 1
+ 71 17
+ 1053 1124
+ 1199 94
= 1200 1
+ 70 17
+ 69 1202
+ 1124 94
+ 1053 1204
+ 1053 1
= 1205 1206
* 94 6
= 1 1208
mulS 17 1
law 1210
refl 1159
law 1212
subst 1209 1159 1202 1211 1213
refl 1203
law 1215
subst 1207 1202 1159 1214 1216
+ 1199 1
+ 1053 1126
= 1218 1219
* 173 94
+ 1221 5
+ 1222 1
+ 1221 8
= 1223 1224
all 1225
spec 23 69 209
spec 1226 70 1227
spec 1220 17 1228
subst 1201 1203 1160 1217 1229
= 1196 410
refl 1194
law 1232
subst 1231 68 71 209 1233
subst 1197 1198 1160 1230 1234
mulS 17 8
law 1236
subst 1193 1194 1160 1235 1237
= 1188 1068
addS 5 1
law 1240
refl 1158
law 1242
subst 1239 679 9 1241 1243
subst 1189 1190 1160 1238 1244
intro 1245
gen 1246
mp 1163 1187 1247
gen 1248
gen 1249
mp 75 1157 1250
intro 1251
* 130 5
= 1019 1253
imp 65 1254
all 1255
= 1025 48
ind 65
= 1032 1
* 0 5
= 1 1260
spec 49 1 209
refl 48
law 1263
subst 1261 48 0 1262 1264
subst 1259 0 48 1265 1037
mp 1257 1258 1266
= 1070 1
= 1066 1
+ 64 5
* 6 17
= 1 1271
spec 62 1 209
spec 61 5 1273
refl 1253
law 1275
subst 1272 1253 1270 1274 1276
= 1066 42
refl 1064
law 1279
subst 1278 59 64 209 1280
subst 1269 1270 1253 1277 1281
subst 1268 1064 1253 1282 1073
intro 1283
gen 1284
mp 1256 1267 1285
gen 1286
mp 67 1252 1287
intro 1288
* 6 130
+ 1019 130
= 1290 1291
imp 61 1292
all 1293
* 130 0
+ 1025 0
= 1295 1296
ind 61
* 6 0
= 1299 1
+ 1032 0
= 1 1301
add0 1025
law 1303
refl 1296
law 1305
subst 1302 1296 1025 1304 1306
subst 1031 1025 1296 1307 1040
mul0 130
law 1309
subst 1300 0 1296 1308 1310
mp 1297 1298 1311
* 113 6
= 1313 1
+ 58 6
* 113 5
+ 1316 113
= 1317 1
+ 60 6
+ 69 5
+ 1320 113
= 1321 1
+ 60 5
s 1323
+ 1320 17
s 1325
= 1326 1
+ 1064 1
s 1328
+ 1066 5
s 1330
= 1331 1
+ 1064 130
+ 1066 6
= 1334 681
refl 1333
law 1336
subst 1335 1064 1019 1076 1337
= 1 1334
addS 1064 1
law 1340
subst 1339 1333 1329 1341 1337
subst 1332 1333 1291 1338 1342
= 1326 130
+ 1320 1
+ 1081 5
= 1345 1346
+ 1053 5
+ 1348 1
+ 1206 5
= 1349 1350
all 1351
spec 29 59 209
spec 1352 1 1353
spec 1347 5 1354
refl 1324
law 1356
subst 1344 1323 1328 1355 1357
subst 1327 1329 1291 1343 1358
addS 60 5
law 1360
subst 1322 1324 1291 1359 1361
= 1317 685
refl 1315
law 1364
subst 1363 58 60 209 1365
subst 1318 1319 1291 1362 1366
mulS 6 1
law 1368
subst 1314 1315 1291 1367 1369
intro 1370
gen 1371
mp 1294 1312 1372
gen 1373
mp 63 1289 1374
intro 1375
* 51 130
= 1377 130
imp 56 1378
all 1379
* 51 0
= 1381 0
ind 56
mul0 51
law 1384
mp 1382 1383 1385
* 51 6
= 1387 1
+ 55 51
* 51 5
+ 1390 51
= 1391 1
+ 55 0
s 1393
+ 1390 0
s 1395
= 1396 1
s 55
s 1390
= 1399 130
refl 1398
law 1401
subst 1400 55 1 209 1402
= 1396 130
add0 55
law 1405
refl 1394
law 1407
subst 1404 1393 55 1406 1408
subst 1397 1398 130 1403 1409
addS 55 0
law 1411
subst 1392 1394 130 1410 1412
mulS 51 1
law 1414
subst 1388 1389 130 1413 1415
intro 1416
gen 1417
mp 1380 1386 1418
mp 57 1376 1419
intro 1420
* 5 51
= 1422 1
+ 1025 1
+ 1032 5
= 1425 1
= 1425 13
refl 1424
law 1428
subst 1427 1025 0 1037 1429
subst 1426 2 1 1012 1430
mulS 1 0
law 1432
subst 1423 1424 1 1431 1433
gen 1434
mp 54 1421 1435
intro 1436
* 0 130
= 1438 0
imp 49 1439
all 1440
* 0 0
= 1442 0
ind 49
mul0 0
law 1445
mp 1443 1444 1446
* 0 6
= 1448 1
+ 48 0
+ 1260 0
= 1451 1
add0 48
law 1453
subst 1452 48 0 209 1454
mulS 0 1
law 1456
subst 1449 1450 0 1455 1457
intro 1458
gen 1459
mp 1441 1447 1460
mp 50 1437 1461
intro 1462
= 95 25
= 94 17
imp 1464 1465
= 179 8
= 173 5
imp 1467 1468
all 1469
spec 40 17 209
spec 1470 5 1471
spec 1466 1 1472
= 797 1
spec 14 5 446
subst 1474 13 8 1475 209
subst 240 42 8 1476 840
mp 36 1473 1477
intro 1478
gen 1479
gen 1480
gen 1481
mp 47 1463 1482
intro 1483
+ 17 130
= 1485 679
imp 1486 37
imp 38 1487
all 1488
= 308 299
imp 1490 145
ind 38
= 532 1
subst 1493 299 1 315 209
subst 368 308 1 1494 702
intro 1495
mp 1491 1492 1496
= 792 9
inj 25 8
law 1499
+ 94 6
= 1501 1
subst 1502 679 9 1241 209
= 1 1501
addS 17 1
law 1505
refl 1485
law 1507
subst 1504 1485 792 1506 1508
subst 795 1485 9 1503 1509
mp 1498 1500 1510
mp 36 209 1511
intro 1512
intro 1513
gen 1514
mp 1489 1497 1515
gen 1516
gen 1517
mp 41 1484 1518
intro 1519
+ 94 18
= 1521 1
+ 241 5
= 1523 1
+ 963 1
+ 17 94
+ 1526 1
+ 17 95
= 1527 1528
spec 949 17 950
spec 1529 1 1530
= 1523 13
spec 808 5 809
refl 19
law 1534
subst 1532 18 963 1533 1535
subst 1524 1525 31 1531 1536
= 1 1523
+ 241 1
+ 94 25
= 1539 1540
= 922 900
all 1542
spec 23 17 209
spec 1543 5 1544
spec 1541 1 1545
subst 1538 19 20 1546 1535
subst 1522 19 31 1537 1547
gen 1548
gen 1549
gen 1550
mp 35 1520 1551
intro 1552
+ 17 13
+ 239 17
= 1 1555
spec 1543 1 1544
spec 948 5 1557
refl 26
law 1559
subst 1556 26 1554 1558 1560
= 1521 95
refl 20
law 1563
subst 1562 8 13 713 1564
subst 1522 1554 26 1561 1565
subst 1524 20 26 1566 1546
gen 1567
gen 1568
gen 1569
mp 30 1553 1570
intro 1571
+ 18 130
+ 17 679
= 1573 1574
imp 21 1575
all 1576
+ 8 0
+ 5 299
= 1578 1579
ind 21
+ 18 0
= 1582 1
= 18 25
= 1 308
refl 299
law 1586
subst 1585 299 1 315 1587
refl 8
law 1589
subst 1584 1 299 1588 1590
add0 8
law 1592
subst 1583 8 1579 1591 1593
mp 1580 1581 1594
+ 241 6
= 1596 1
s 19
s 1523
= 1599 1
s 20
s 1521
= 1602 1
+ 17 9
+ 94 1191
= 1605 95
= 1 693
subst 1607 679 9 1241 761
refl 1604
law 1609
subst 1606 9 679 1608 1610
= 1 1605
addS 17 8
law 1613
subst 1612 1604 1601 1614 1610
subst 1603 1604 1574 1611 1615
= 1599 130
refl 1598
law 1618
subst 1617 19 20 209 1619
subst 1600 1601 1574 1616 1620
addS 18 1
law 1622
subst 1597 1598 1574 1621 1623
intro 1624
gen 1625
mp 1577 1595 1626
gen 1627
gen 1628
mp 24 1572 1629
intro 1630
+ 130 5
= 679 1632
imp 14 1633
all 1634
= 299 2
ind 14
+ 0 5
= 1 1638
refl 2
law 1640
subst 1639 2 1 1012 1641
subst 309 1 2 1642 315
mp 1636 1637 1643
= 1191 1
s 13
+ 6 17
= 1 1647
spec 11 1 209
spec 10 5 1649
refl 1632
law 1651
subst 1648 1632 1646 1650 1652
= 1191 130
refl 9
law 1655
subst 1654 8 13 209 1656
subst 1645 1646 1632 1653 1657
subst 694 9 1632 1658 1241
intro 1659
gen 1660
mp 1635 1644 1661
gen 1662
mp 16 1631 1663
intro 1664
+ 6 130
s 679
= 1666 1667
imp 10 1668
all 1669
+ 130 0
= 1671 451
ind 10
+ 6 0
= 1674 1
subst 646 1 299 1588 668
add0 130
law 1677
subst 1675 130 451 1676 1678
mp 1672 1673 1679
+ 113 6
= 1681 1
s 7
s 695
= 1684 1
s 9
s 1191
= 1687 130
refl 1686
law 1689
subst 1688 9 679 1608 1690
= 1684 130
refl 1683
law 1693
subst 1692 7 9 209 1694
subst 1685 1686 1667 1691 1695
addS 6 1
law 1697
subst 1682 1683 1667 1696 1698
intro 1699
gen 1700
mp 1670 1680 1701
gen 1702
mp 12 1665 1703
intro 1704
+ 0 130
= 1706 130
imp 3 1707
all 1708
+ 0 0
= 1710 0
ind 3
add0 0
law 1713
mp 1711 1712 1714
+ 0 6
= 1716 1
s 2
s 1638
= 1719 130
refl 1718
law 1721
subst 1720 2 1 209 1722
addS 0 1
law 1724
subst 1717 1718 130 1723 1725
intro 1726
gen 1727
mp 1709 1715 1728
mp 4 1705 1729"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n3 : Nat, (((n0 + n3) = n1) → False)) → False) → (n2 = 0)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 + n2) = n0) → (((∃ n3 : Nat, ((n1 + n3) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = n1)) → (n2 = 0))))))) :=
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
