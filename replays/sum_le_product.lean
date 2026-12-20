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
= 4 11
imp 12 7
all 13
imp 14 7
+ 11 5
+ 16 3
* 5 11
= 17 18
imp 19 7
all 20
imp 21 7
imp 15 22
imp 10 23
all 24
all 25"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
s 39
+ 70 1
= 71 17
bot
imp 72 73
all 74
hyp
v n3
+ 17 77
+ 78 1
* 77 17
= 79 80
imp 81 73
all 82
imp 83 73
v n4
+ 77 85
+ 86 1
* 85 77
= 87 88
imp 89 73
all 90
imp 91 73
+ 8 47
+ 78 93
= 94 80
spec 90 93 76
+ 77 1
+ 18 57
+ 97 98
* 1 77
= 99 100
+ 70 5
= 1 85
+ 70 17
= 1 104
refl 102
law 106
subst 105 102 77 76 107
refl 77
law 109
subst 103 77 102 108 110
+ 1 104
+ 112 98
* 104 1
= 113 114
= 1 77
= 1 102
refl 71
law 118
subst 117 71 17 76 119
refl 17
law 121
subst 116 17 71 120 122
+ 102 104
+ 124 98
= 125 1
+ 5 5
+ 52 127
+ 1 128
+ 1 129
+ 39 130
+ 39 131
+ 39 132
+ 39 133
* 102 71
* 104 102
= 1 136
= 136 1
+ 39 5
+ 39 139
+ 39 1
+ 39 141
* 140 142
+ 39 17
+ 39 144
* 145 140
= 146 1
+ 39 129
+ 39 148
+ 142 149
* 5 17
+ 17 17
+ 151 152
+ 5 153
+ 39 154
+ 39 155
+ 140 156
= 157 1
+ 141 149
+ 39 159
+ 139 156
+ 39 161
= 162 141
= 161 1
+ 1 149
+ 39 165
+ 5 156
+ 39 167
= 168 141
= 167 1
+ 1 148
+ 39 171
+ 5 155
+ 39 173
= 174 141
+ 5 141
+ 39 8
= 176 177
spec 34 1 76
spec 33 39 179
spec 178 129 180
refl 172
law 182
subst 175 171 131 181 183
spec 178 148 180
subst 170 172 132 184 185
refl 166
law 187
subst 169 165 132 186 188
+ 139 1
= 190 177
all 191
spec 23 39 76
spec 192 1 193
spec 191 149 194
subst 164 166 133 189 195
refl 160
law 197
subst 163 159 133 196 198
+ 140 1
+ 39 190
= 200 201
spec 192 141 193
spec 202 149 203
subst 158 160 134 199 204
* 39 142
* 139 142
+ 206 207
* 39 140
* 144 140
+ 209 210
= 211 1
+ 142 207
+ 140 210
= 214 200
= 210 1
+ 142 128
+ 140 153
= 218 1
+ 141 128
+ 39 220
+ 139 153
+ 39 222
= 223 141
spec 191 128 194
refl 221
law 226
subst 224 220 148 225 227
spec 202 128 203
subst 219 221 149 228 229
* 5 142
+ 206 231
* 17 140
+ 209 233
= 234 1
+ 142 231
+ 140 233
= 237 200
= 233 1
+ 52 5
+ 5 240
+ 151 1
+ 17 242
+ 151 25
= 243 244
+ 77 8
+ 5 97
= 246 247
all 248
spec 34 5 76
spec 249 52 250
spec 245 5 251
* 5 39
* 5 141
+ 253 254
* 17 39
* 17 139
+ 256 257
= 258 1
+ 5 254
+ 17 257
= 261 25
= 257 1
+ 5 52
+ 1 17
= 25 265
spec 15 5 76
spec 266 52 267
+ 253 47
+ 256 57
= 270 1
+ 5 47
+ 17 57
= 273 25
* 1 17
= 58 275
spec 54 5 76
spec 276 1 277
refl 272
law 279
subst 274 47 52 278 280
+ 1 57
= 270 282
spec 41 5 76
refl 269
law 285
subst 283 253 5 284 286
subst 271 272 264 281 287
* 17 141
+ 256 58
= 289 290
* 77 8
* 77 5
* 77 1
+ 293 294
= 292 295
all 296
spec 62 5 76
spec 297 39 298
spec 291 1 299
subst 263 269 264 288 300
subst 263 264 240 268 301
refl 260
law 303
subst 262 254 240 302 304
+ 1 257
= 258 306
refl 255
law 308
subst 307 253 5 284 309
subst 259 260 241 305 310
spec 291 141 299
subst 239 255 241 311 312
subst 239 241 128 252 313
refl 236
law 315
subst 238 231 128 314 316
+ 1 233
= 234 318
= 209 1
* 39 39
* 39 141
+ 321 322
* 39 139
+ 321 324
= 325 1
+ 39 322
+ 39 324
= 328 141
= 324 1
+ 321 43
* 39 5
+ 321 332
= 333 1
+ 39 43
+ 39 332
= 336 141
spec 44 1 76
refl 335
law 339
subst 337 43 1 338 340
+ 1 332
= 333 342
spec 44 39 76
refl 331
law 345
subst 343 321 39 344 346
subst 334 335 141 341 347
= 322 331
* 39 8
+ 332 43
= 350 351
all 352
spec 62 39 76
spec 353 39 354
spec 349 1 355
subst 330 331 141 348 356
refl 327
law 358
subst 329 322 141 357 359
+ 1 324
= 325 361
refl 323
law 363
subst 362 321 39 344 364
subst 326 327 142 360 365
spec 349 141 355
subst 320 323 142 366 367
refl 232
law 369
subst 319 206 142 368 370
subst 235 236 217 317 371
* 144 1
+ 43 58
= 373 374
* 139 1
+ 43 47
= 376 377
all 378
spec 68 39 76
spec 379 5 380
spec 375 142 381
subst 216 232 217 372 382
subst 216 217 149 230 383
refl 213
law 385
subst 215 207 149 384 386
+ 1 210
= 211 388
refl 208
law 390
subst 389 206 142 368 391
subst 212 213 150 387 392
* 145 1
+ 43 373
= 394 395
spec 379 139 380
spec 396 142 397
subst 147 208 150 393 398
subst 147 150 134 205 399
* 140 71
* 145 102
= 402 394
= 102 1
+ 39 39
+ 405 1
= 406 142
spec 192 39 193
spec 407 1 408
= 102 13
= 1 405
= 405 1
+ 39 0
s 413
s 1
= 414 415
add0 39
law 417
refl 414
law 419
subst 416 413 39 418 420
addS 39 0
law 422
subst 412 414 70 421 423
refl 405
law 425
subst 411 405 70 424 426
subst 410 70 405 427 119
subst 404 406 142 409 428
refl 401
law 430
subst 403 71 142 429 431
* 1 102
= 136 433
= 104 1
+ 405 5
spec 407 5 408
= 104 265
subst 438 70 405 427 107
subst 435 436 140 437 439
refl 135
law 441
subst 434 102 140 440 442
subst 138 401 143 432 443
subst 138 143 134 400 444
subst 137 135 134 445 442
+ 39 13
+ 39 447
+ 39 448
+ 39 449
+ 1 240
+ 450 451
+ 5 17
+ 39 453
+ 39 454
+ 39 455
+ 39 456
+ 151 17
+ 5 458
+ 457 459
= 460 1
+ 449 451
+ 39 462
+ 456 459
+ 39 464
= 465 141
= 464 1
+ 448 451
+ 39 468
+ 455 459
+ 39 470
= 471 141
= 470 1
+ 447 451
+ 39 474
+ 454 459
+ 39 476
= 477 141
= 476 1
+ 13 451
+ 39 480
+ 453 459
+ 39 482
= 483 141
= 482 1
+ 5 451
+ 1 486
+ 17 459
+ 5 488
= 489 8
= 488 1
+ 1 241
+ 17 458
+ 5 493
= 494 8
refl 492
law 496
subst 495 241 128 252 497
spec 249 1 250
spec 32 240 499
subst 491 492 129 498 500
refl 487
law 502
subst 490 486 129 501 503
+ 453 1
= 505 31
spec 23 1 76
spec 22 5 507
spec 506 451 508
subst 485 487 130 504 509
refl 481
law 511
subst 484 480 130 510 512
+ 454 1
+ 39 505
= 514 515
spec 192 13 193
spec 516 451 517
subst 479 481 131 513 518
refl 475
law 520
subst 478 474 131 519 521
+ 455 1
+ 39 514
= 523 524
spec 192 447 193
spec 525 451 526
subst 473 475 132 522 527
refl 469
law 529
subst 472 468 132 528 530
+ 456 1
+ 39 523
= 532 533
spec 192 448 193
spec 534 451 535
subst 467 469 133 531 536
refl 463
law 538
subst 466 462 133 537 539
+ 457 1
+ 39 532
= 541 542
spec 192 449 193
spec 543 451 544
subst 461 463 134 540 545
+ 450 93
+ 457 98
= 548 541
= 98 1
+ 13 52
+ 453 151
= 552 1
+ 1 264
+ 17 151
+ 5 555
= 556 8
refl 554
law 558
subst 557 264 240 268 559
spec 506 52 508
subst 553 554 451 560 561
+ 13 47
+ 453 57
= 564 505
refl 563
law 566
subst 565 47 52 278 567
= 98 282
spec 266 1 267
refl 93
law 571
subst 569 8 13 570 572
subst 550 563 551 568 573
subst 550 551 451 562 574
refl 547
law 576
subst 549 93 451 575 577
+ 1 98
= 125 579
+ 71 102
= 124 1
+ 142 140
+ 140 145
= 584 1
+ 141 140
+ 39 586
+ 139 145
+ 39 588
= 589 141
= 588 1
+ 1 140
+ 39 592
+ 5 145
+ 39 594
= 595 141
= 594 1
+ 1 139
+ 39 598
+ 5 144
+ 39 600
= 601 141
spec 178 5 180
refl 599
law 604
subst 602 598 447 603 605
spec 178 139 180
subst 597 599 448 606 607
refl 593
law 609
subst 596 592 448 608 610
spec 191 140 194
subst 591 593 449 611 612
refl 587
law 614
subst 590 586 449 613 615
spec 202 140 203
subst 585 587 450 616 617
+ 142 102
+ 140 104
= 620 200
refl 619
law 622
subst 621 102 140 440 623
= 124 112
refl 581
law 626
subst 625 71 142 429 627
subst 582 619 583 624 628
subst 582 583 450 618 629
+ 581 93
refl 631
law 632
subst 580 581 450 630 633
subst 126 547 452 578 634
subst 126 452 134 546 635
subst 126 134 135 446 636
subst 115 71 17 123 637
subst 101 102 77 111 638
mp 95 96 639
intro 640
mp 92 76 641
intro 642
gen 643
mp 75 76 644
intro 645
dne 646
mp 84 76 647
intro 648
gen 649
mp 75 76 650
intro 651
dne 652
intro 653
intro 654
gen 655
gen 656
intro 657
+ 77 17
* 659 5
= 660 1
* 1 18
* 5 659
= 663 1
+ 275 52
* 5 77
+ 666 151
= 667 1
+ 58 52
+ 293 151
+ 293 1
= 670 671
spec 54 1 76
spec 53 5 673
refl 669
law 675
subst 672 52 47 674 676
+ 1 151
= 667 678
spec 53 17 673
refl 665
law 681
subst 679 275 58 680 682
subst 668 669 65 677 683
* 5 97
+ 666 47
= 685 686
spec 62 1 76
spec 61 17 688
spec 687 5 689
subst 664 665 65 684 690
* 659 1
* 1 659
= 692 693
spec 54 18 76
spec 694 1 695
subst 661 662 65 691 696
gen 697
gen 698
gen 699
mp 69 658 700
intro 701
+ 5 415
* 17 703
* 17 415
+ 57 705
= 704 706
imp 60 707
all 708
+ 1 0
* 5 710
* 5 0
+ 47 712
= 711 713
ind 60
+ 5 0
* 17 716
= 717 1
= 57 1
+ 47 0
+ 57 0
+ 57 1
= 721 722
* 17 0
= 1 724
mul0 5
law 726
refl 712
law 728
subst 725 712 0 727 729
refl 720
law 731
subst 723 0 712 730 732
= 1 721
add0 47
law 735
subst 734 720 47 736 732
subst 719 720 713 733 737
= 717 58
add0 1
law 740
refl 711
law 742
subst 739 710 1 741 743
subst 718 47 713 738 744
mp 714 715 745
+ 17 6
* 77 747
= 748 1
* 17 9
s 18
* 77 751
= 752 1
+ 56 17
* 77 18
+ 755 77
= 756 1
+ 59 17
+ 80 293
+ 759 77
= 760 1
+ 58 17
+ 57 762
+ 293 77
+ 80 764
+ 80 1
= 765 766
* 77 6
= 1 768
mulS 17 1
law 770
refl 705
law 772
subst 769 705 762 771 773
refl 763
law 775
subst 767 762 705 774 776
+ 759 1
+ 80 671
= 778 779
+ 88 5
+ 781 1
+ 88 8
= 782 783
all 784
spec 23 57 76
spec 785 58 786
spec 780 17 787
subst 761 763 706 777 788
+ 1 77
= 756 790
refl 754
law 792
subst 791 56 59 76 793
subst 757 758 706 789 794
mulS 17 8
law 796
subst 753 754 706 795 797
= 748 294
addS 5 1
law 800
refl 704
law 802
subst 799 703 9 801 803
subst 749 750 706 798 804
intro 805
gen 806
mp 709 746 807
gen 808
gen 809
mp 63 702 810
intro 811
* 5 415
* 415 5
= 813 814
imp 53 815
all 816
* 1 0
= 818 36
ind 53
= 712 1
* 0 5
= 1 822
spec 37 1 76
refl 36
law 825
subst 823 36 0 824 826
mul0 1
law 828
subst 821 0 36 827 829
mp 819 820 830
* 17 6
= 832 1
+ 47 5
+ 57 17
= 835 1
* 6 17
= 1 837
spec 50 1 76
spec 49 5 839
refl 814
law 841
subst 838 814 240 840 842
= 835 265
refl 834
law 845
subst 844 47 52 76 846
subst 836 240 814 843 847
mulS 5 1
law 849
subst 833 834 814 848 850
intro 851
gen 852
mp 817 831 853
gen 854
mp 55 812 855
intro 856
* 6 415
+ 813 415
= 858 859
imp 49 860
all 861
* 415 0
+ 818 0
= 863 864
ind 49
* 6 0
= 867 1
= 0 1
+ 712 0
= 1 870
add0 818
law 872
refl 864
law 874
subst 871 864 818 873 875
= 1 712
refl 818
law 878
subst 877 818 0 829 879
subst 869 818 864 876 880
mul0 415
law 882
subst 868 0 864 881 883
mp 865 866 884
s 17
* 886 6
= 887 1
+ 46 6
* 886 5
+ 890 886
= 891 1
+ 48 6
+ 57 5
+ 894 886
= 895 1
+ 48 5
s 897
+ 894 17
s 899
= 900 1
+ 834 1
s 902
+ 835 5
s 904
= 905 1
+ 834 415
+ 835 6
+ 1 6
= 908 909
= 1 832
refl 813
law 912
subst 911 813 834 850 913
refl 907
law 915
subst 910 834 813 914 916
= 1 908
addS 834 1
law 919
subst 918 907 903 920 916
subst 906 907 859 917 921
= 900 415
+ 894 1
+ 722 5
= 924 925
+ 80 5
+ 927 1
+ 766 5
= 928 929
all 930
spec 29 47 76
spec 931 1 932
spec 926 5 933
refl 898
law 935
subst 923 897 902 934 936
subst 901 903 859 922 937
addS 48 5
law 939
subst 896 898 859 938 940
+ 1 886
= 891 942
refl 889
law 944
subst 943 46 48 76 945
subst 892 893 859 941 946
mulS 6 1
law 948
subst 888 889 859 947 949
intro 950
gen 951
mp 862 885 952
gen 953
mp 51 857 954
intro 955
* 39 415
= 957 415
imp 44 958
all 959
* 39 0
= 961 0
ind 44
mul0 39
law 964
mp 962 963 965
* 39 6
= 967 1
+ 43 39
+ 332 39
= 970 1
+ 43 0
s 972
+ 332 0
s 974
= 975 1
s 43
s 332
= 978 415
refl 977
law 980
subst 979 43 1 76 981
= 975 415
add0 43
law 984
refl 973
law 986
subst 983 972 43 985 987
subst 976 977 415 982 988
addS 43 0
law 990
subst 971 973 415 989 991
mulS 39 1
law 993
subst 968 969 415 992 994
intro 995
gen 996
mp 960 966 997
mp 45 956 998
intro 999
= 253 1
+ 818 1
+ 712 5
= 1003 1
spec 3 1 76
= 1003 13
refl 1002
law 1007
subst 1006 818 0 829 1008
subst 1004 2 1 1005 1009
mulS 1 0
law 1011
subst 1001 1002 1 1010 1012
gen 1013
mp 42 1000 1014
intro 1015
* 0 415
= 1017 0
imp 37 1018
all 1019
* 0 0
= 1021 0
ind 37
mul0 0
law 1024
mp 1022 1023 1025
* 0 6
= 1027 1
+ 36 0
+ 822 0
= 1030 1
add0 36
law 1032
subst 1031 36 0 76 1033
mulS 0 1
law 1035
subst 1028 1029 0 1034 1036
intro 1037
gen 1038
mp 1020 1026 1039
mp 38 1016 1040
intro 1041
+ 77 18
= 1043 1
+ 659 5
= 1045 1
+ 17 97
= 79 1047
+ 77 5
+ 1049 1
= 1050 246
all 1051
spec 23 5 76
spec 1052 17 1053
spec 1048 1 1054
= 1045 13
= 97 790
spec 15 17 76
spec 1057 5 1058
refl 19
law 1060
subst 1056 18 453 1059 1061
subst 1046 505 31 1055 1062
= 1 1045
+ 659 1
+ 77 25
= 1065 1066
+ 85 5
+ 1068 1
+ 85 8
= 1069 1070
all 1071
spec 23 17 76
spec 1072 5 1073
spec 1067 1 1074
subst 1064 19 20 1075 1061
subst 1044 19 31 1063 1076
gen 1077
gen 1078
gen 1079
mp 35 1042 1080
intro 1081
+ 17 13
+ 1049 17
= 1 1084
spec 1072 1 1073
spec 1051 5 1086
refl 26
law 1088
subst 1085 26 1083 1087 1089
= 1043 97
refl 20
law 1092
subst 1091 8 13 570 1093
subst 1044 1083 26 1090 1094
subst 1046 20 26 1095 1075
gen 1096
gen 1097
gen 1098
mp 30 1082 1099
intro 1100
+ 18 415
+ 17 703
= 1102 1103
imp 21 1104
all 1105
+ 8 0
+ 5 710
= 1107 1108
ind 21
+ 18 0
= 1111 1
= 18 25
= 1 716
refl 710
law 1115
subst 1114 710 1 741 1116
refl 8
law 1118
subst 1113 1 710 1117 1119
add0 8
law 1121
subst 1112 8 1108 1120 1122
mp 1109 1110 1123
+ 659 6
= 1125 1
s 19
s 1045
= 1128 1
s 20
s 1043
= 1131 1
+ 17 9
+ 77 751
= 1134 97
= 1 747
refl 703
law 1137
subst 1136 703 9 801 1138
refl 1133
law 1140
subst 1135 9 703 1139 1141
= 1 1134
addS 17 8
law 1144
subst 1143 1133 1130 1145 1141
subst 1132 1133 1103 1142 1146
= 1128 415
refl 1127
law 1149
subst 1148 19 20 76 1150
subst 1129 1130 1103 1147 1151
addS 18 1
law 1153
subst 1126 1127 1103 1152 1154
intro 1155
gen 1156
mp 1106 1124 1157
gen 1158
gen 1159
mp 24 1101 1160
intro 1161
+ 415 5
= 703 1163
imp 14 1164
all 1165
= 710 2
ind 14
= 716 1
+ 0 5
= 1 1170
refl 2
law 1172
subst 1171 2 1 1005 1173
subst 1169 1 2 1174 741
mp 1167 1168 1175
= 747 1
= 751 1
s 13
+ 6 17
= 1 1180
spec 11 1 76
spec 10 5 1182
refl 1163
law 1184
subst 1181 1163 1179 1183 1185
= 751 415
refl 9
law 1188
subst 1187 8 13 76 1189
subst 1178 1179 1163 1186 1190
subst 1177 9 1163 1191 801
intro 1192
gen 1193
mp 1166 1176 1194
gen 1195
mp 16 1162 1196
intro 1197
+ 6 415
s 703
= 1199 1200
imp 10 1201
all 1202
+ 415 0
s 710
= 1204 1205
ind 10
+ 6 0
= 1208 1
= 6 415
refl 415
law 1211
subst 1210 1 710 1117 1212
add0 415
law 1214
subst 1209 415 1205 1213 1215
mp 1206 1207 1216
+ 886 6
= 1218 1
s 7
+ 886 5
s 1221
= 1222 1
s 9
s 751
= 1225 415
refl 1224
law 1227
subst 1226 9 703 1139 1228
= 1222 415
refl 1220
law 1231
subst 1230 7 9 76 1232
subst 1223 1224 1200 1229 1233
addS 6 1
law 1235
subst 1219 1220 1200 1234 1236
intro 1237
gen 1238
mp 1203 1217 1239
gen 1240
mp 12 1198 1241
intro 1242
+ 0 415
= 1244 415
imp 3 1245
all 1246
+ 0 0
= 1248 0
ind 3
add0 0
law 1251
mp 1249 1250 1252
+ 0 6
= 1254 1
s 2
s 1170
= 1257 415
refl 1256
law 1259
subst 1258 2 1 76 1260
addS 0 1
law 1262
subst 1255 1256 415 1261 1263
intro 1264
gen 1265
mp 1247 1253 1266
mp 4 1243 1267"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, ((((n1 + n0) + n2) = (n0 * n1)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∃ n2 : Nat, (((n1 + n0) + n2) = (n0 * n1))))))) :=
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
