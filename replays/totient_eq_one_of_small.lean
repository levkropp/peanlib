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
z
s 1
= 0 2
bot
imp 3 4
s 2
= 0 6
imp 5 7
v n0
+ 2 9
* 2 0
s 11
= 10 12
imp 13 4
all 14
imp 15 4
v n2
* 9 12
+ 18 1
= 17 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 16 24
imp 25 4
s 17
+ 27 9
v n6
= 28 29
imp 30 4
all 31
imp 32 4
s 0
+ 34 9
v n3
* 27 36
s 37
= 35 38
imp 39 4
all 40
imp 41 4
v n4
* 9 38
+ 44 0
= 43 45
imp 46 4
all 47
imp 48 4
imp 49 4
imp 42 50
imp 51 4
* 0 9
v n7
= 53 54
imp 55 4
all 56
imp 57 4
= 53 36
imp 59 4
all 60
imp 61 4
= 9 2
imp 62 63
imp 58 64
all 65
s 34
+ 67 9
s 27
* 69 36
s 70
= 68 71
imp 72 4
all 73
imp 74 4
* 9 71
+ 76 34
= 43 77
imp 78 4
all 79
imp 80 4
imp 81 4
imp 75 82
imp 83 4
imp 66 84
imp 66 4
= 35 71
imp 87 4
all 88
imp 89 4
+ 76 0
= 43 91
imp 92 4
all 93
imp 94 4
imp 95 4
imp 90 96
imp 97 4
imp 86 98
imp 99 4
imp 85 100
imp 101 4
imp 52 102
imp 33 103
all 104
all 105
s 36
+ 107 9
s 43
* 109 0
s 110
= 108 111
imp 112 4
all 113
imp 114 4
* 9 111
+ 116 36
= 17 117
imp 118 4
all 119
imp 120 4
imp 121 4
imp 115 122
imp 123 4
imp 124 4
imp 106 125
imp 126 4
imp 127 4
imp 26 128
imp 129 4
imp 130 4
all 131
imp 132 4
imp 133 4
all 134
imp 135 4
imp 136 63
imp 8 137
all 138
all 139"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 215 234
all 235
all 236
s 142
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 127
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 219
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 127
= 184 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 142
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 142
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 119
imp 274 287
all 288
all 289
all 290
all 291
* 183 127
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 142 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 142
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 142
s 322
= 184 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 119
imp 336 349
all 350
all 351
all 352
all 353
all 354
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
= 184 0
imp 372 89
all 373
imp 374 89
v n7
= 59 376
imp 377 89
all 378
imp 379 89
= 59 127
imp 381 89
all 382
imp 383 89
= 1 51
imp 384 385
imp 380 386
all 387
s 6
+ 389 1
s 183
* 391 127
s 392
= 390 393
imp 394 89
all 395
imp 396 89
* 1 393
+ 398 6
= 142 399
imp 400 89
all 401
imp 402 89
imp 403 89
imp 397 404
imp 405 89
imp 388 406
imp 388 89
= 7 393
imp 409 89
all 410
imp 411 89
+ 398 5
= 142 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 408 420
imp 421 89
imp 407 422
imp 423 89
imp 307 424
imp 375 425
all 426
all 427
+ 261 1
= 429 358
imp 430 89
all 431
imp 432 89
+ 363 127
= 17 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 433 439
imp 440 89
imp 441 89
imp 428 442
imp 443 89
imp 444 89
imp 371 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 206
all 454
all 455
= 356 6
imp 457 89
all 458
imp 459 89
all 460
= 279 17
imp 462 89
all 463
imp 464 89
imp 465 89
imp 278 466
imp 467 89
imp 468 89
all 469
imp 470 89
all 471
all 472
imp 316 307
all 474
all 475
all 476
all 477
imp 307 89
all 479
imp 480 89
all 481
all 482
all 483
v n6
s 485
= 184 486
imp 487 89
all 488
imp 489 89
v n8
= 59 491
imp 492 89
all 493
imp 494 89
imp 495 386
all 496
imp 497 406
imp 497 89
imp 499 420
imp 500 89
imp 498 501
imp 502 89
imp 307 503
imp 490 504
all 505
all 506
s 238
* 508 5
s 509
= 429 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 127
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
imp 523 89
imp 507 524
imp 525 89
imp 526 89
imp 371 527
imp 528 89
imp 529 89
all 530
imp 531 89
imp 532 89
all 533
imp 534 89
= 184 376
imp 536 89
all 537
imp 538 89
v n9
= 59 540
imp 541 89
all 542
imp 543 89
imp 544 386
all 545
imp 546 406
imp 546 89
imp 548 420
imp 549 89
imp 547 550
imp 551 89
imp 307 552
imp 539 553
all 554
all 555
* 241 5
s 557
= 429 558
imp 559 89
all 560
imp 561 89
* 1 558
+ 563 127
= 17 564
imp 565 89
all 566
imp 567 89
imp 568 89
imp 562 569
imp 570 89
imp 571 89
imp 556 572
imp 573 89
imp 574 89
imp 371 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
= 59 240
imp 584 89
all 585
imp 586 89
= 59 142
imp 588 89
all 589
imp 590 89
imp 591 385
imp 587 592
all 593
imp 594 209
imp 594 89
imp 596 119
imp 597 89
imp 595 598
imp 599 89
imp 600 89
imp 583 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 535 606
all 607
all 608
all 609
= 239 558
imp 611 89
all 612
imp 613 89
+ 563 142
= 17 615
imp 616 89
all 617
imp 618 89
imp 619 89
imp 614 620
imp 621 89
imp 622 89
imp 556 623
imp 624 89
imp 625 89
imp 371 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 631 89
all 632
imp 633 89
imp 583 119
imp 634 635
all 636
all 637
all 638
all 639
= 356 17
imp 641 89
all 642
imp 643 89
= 356 5
imp 645 89
all 646
imp 647 89
= 356 69
imp 649 89
all 650
imp 651 89
imp 648 652
imp 644 653
all 654
all 655
* 127 1
= 657 17
imp 658 89
all 659
imp 660 89
= 657 69
imp 662 89
all 663
imp 664 89
imp 661 665
all 666
all 667
all 668
imp 188 123
all 670
all 671
= 25 69
imp 673 89
all 674
imp 675 89
imp 648 676
all 677
all 678
= 8 127
imp 680 89
all 681
imp 682 89
= 59 17
imp 684 89
all 685
imp 686 89
imp 683 687
imp 648 688
all 689
imp 136 89
imp 690 691
imp 692 89
imp 693 89
imp 648 694
imp 695 89
imp 696 89
all 697
imp 698 89
all 699
all 700
imp 648 212
all 702
* 5 5
* 5 704
s 705
= 58 706
imp 707 89
all 708
imp 709 89
imp 648 710
all 711
* 127 17
* 713 59
* 163 70
= 714 715
all 716
all 717
all 718
all 719
= 356 142
imp 721 89
all 722
imp 723 89
= 8 142
imp 725 89
all 726
imp 727 89
imp 728 587
imp 648 729
all 730
= 25 127
imp 732 89
all 733
imp 734 89
* 183 240
s 736
* 737 5
* 261 240
s 739
* 740 1
s 741
= 738 742
imp 743 89
all 744
imp 745 89
imp 746 89
all 747
imp 748 89
imp 234 749
imp 735 750
imp 731 751
imp 724 752
all 753
all 754
all 755
all 756
s 70
* 5 758
+ 759 1
* 17 760
s 761
s 69
* 763 758
= 762 764
all 765
all 766
all 767
imp 219 384
imp 648 769
all 770
= 7 127
imp 772 89
all 773
imp 774 89
* 6 142
s 776
* 777 1
* 323 17
s 779
= 778 780
imp 781 89
all 782
imp 783 89
imp 775 784
all 785
imp 786 89
all 787
imp 788 89
imp 771 789
imp 644 790
all 791
all 792
s 266
+ 713 5
* 794 795
+ 17 796
* 1 795
+ 798 17
* 799 261
+ 800 5
= 797 801
all 802
all 803
all 804
all 805
* 323 1
= 807 5
imp 808 89
all 809
imp 810 89
+ 240 5
= 812 329
imp 813 89
all 814
imp 815 89
imp 816 89
imp 327 817
imp 818 89
imp 811 819
imp 336 820
all 821
all 822
all 823
all 824
all 825
= 356 127
imp 827 89
all 828
imp 829 89
imp 683 591
imp 648 831
all 832
= 5 329
imp 834 89
all 835
imp 836 89
imp 837 89
imp 327 838
imp 839 89
= 184 240
imp 841 89
all 842
imp 843 89
* 183 485
s 845
= 7 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 5
= 376 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
= 127 852
imp 860 89
all 861
imp 862 89
imp 863 89
imp 850 864
imp 865 89
imp 859 866
imp 844 867
all 868
all 869
imp 870 89
imp 840 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 683 876
imp 833 877
imp 830 878
all 879
all 880
all 881
all 882
imp 307 728
all 884
all 885
all 886
all 887
= 143 5
imp 889 89
all 890
imp 891 89
* 183 142
s 893
= 7 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 5
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 859 907
imp 844 908
all 909
all 910
imp 911 89
all 912
imp 913 89
imp 892 914
imp 690 915
imp 648 916
all 917
all 918
all 919
all 920
s 246
= 429 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 127
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
= 184 485
imp 936 89
all 937
imp 938 89
* 183 376
s 940
= 7 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 5
= 491 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 307
imp 939 955
all 956
all 957
imp 958 89
imp 935 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
all 967
all 968
all 969
all 970
* 183 491
s 972
= 7 973
imp 974 89
all 975
imp 976 89
* 1 973
+ 978 5
= 540 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 977 984
imp 985 89
imp 986 859
imp 844 987
all 988
all 989
= 184 127
imp 991 89
all 992
imp 993 89
= 240 900
imp 995 89
all 996
imp 997 89
imp 998 89
imp 898 999
imp 1000 89
imp 1001 859
imp 994 1002
imp 990 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
imp 939 504
all 1012
all 1013
imp 935 89
imp 1014 1015
imp 1016 89
imp 1017 89
imp 371 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 591 386
all 1027
s 261
+ 1029 1
= 1030 510
imp 1031 89
all 1032
imp 1033 89
+ 515 261
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 1042 89
imp 507 1043
imp 1044 89
imp 1045 89
imp 371 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1028 1054
imp 1026 1055
all 1056
all 1057
all 1058
imp 1028 89
imp 1060 535
imp 1026 1061
all 1062
all 1063
all 1064
= 59 485
imp 1066 89
all 1067
imp 1068 89
imp 1069 386
all 1070
imp 1071 406
imp 1071 89
imp 1073 420
imp 1074 89
imp 1072 1075
imp 1076 89
imp 307 1077
imp 375 1078
all 1079
all 1080
imp 371 89
imp 1081 1082
imp 1083 89
imp 1084 89
imp 371 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
all 1093
= 70 5
imp 1095 89
all 1096
imp 1097 89
imp 207 123
imp 1098 1099
all 1100
all 1101
= 48 5
imp 1103 89
all 1104
imp 1105 89
imp 1106 206
all 1107
imp 687 119
imp 1098 1109
all 1110
all 1111
= 59 51
imp 1113 89
all 1114
imp 1115 89
imp 1116 385
all 1117
imp 687 1117
all 1119
imp 89 89
imp 1120 1121
imp 1121 1120
imp 1123 89
imp 1122 1124
imp 1125 89
all 1126
s 51
= 184 1128
imp 1129 89
all 1130
imp 1131 89
= 59 1128
imp 1133 89
all 1134
imp 1135 89
imp 1136 386
all 1137
imp 1138 406
imp 1138 89
imp 1140 420
imp 1141 89
imp 1139 1142
imp 1143 89
imp 307 1144
imp 1132 1145
all 1146
all 1147
s 1128
* 1149 5
s 1150
= 429 1151
imp 1152 89
all 1153
imp 1154 89
* 1 1151
+ 1156 127
= 17 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1155 1162
imp 1163 89
imp 1164 89
imp 1148 1165
imp 1166 89
imp 1167 89
imp 371 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 385
all 1177
imp 687 385
imp 1116 1179
all 1180
imp 1181 1121
imp 1121 1181
imp 1183 89
imp 1182 1184
imp 1185 89
all 1186
= 184 51
imp 1188 89
all 1189
imp 1190 89
imp 1116 386
all 1192
imp 1193 406
imp 1193 89
imp 1195 420
imp 1196 89
imp 1194 1197
imp 1198 89
imp 307 1199
imp 1191 1200
all 1201
all 1202
* 1128 5
s 1204
= 429 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 127
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 89
imp 1203 1219
imp 1220 89
imp 1221 89
imp 371 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 385
all 1231
= 5 51
imp 1233 89
hyp
spec 1177 1 1235
imp 844 1078
all 1237
all 1238
* 261 5
s 1240
= 239 1241
imp 1242 89
all 1243
imp 1244 89
* 1 1241
+ 1246 142
= 17 1247
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
imp 1245 1252
imp 1253 89
imp 1254 89
imp 1239 1255
imp 1256 89
imp 1257 89
imp 371 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
mp 1234 1235 1235
subst 1266 5 1128 1267 1235
mp 1176 1236 1268
mp 385 1235 1269
intro 1270
spec 1231 1 1235
subst 1266 5 51 1235 1235
mp 1230 1272 1273
mp 385 1235 1274
intro 1275
mp 1234 1271 1276
intro 1277
dne 1278
intro 1279
intro 1280
gen 1281
gen 1282
intro 1283
+ 1128 1
= 1285 1205
imp 1286 89
all 1287
imp 1288 89
+ 1210 51
= 17 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 89
imp 1289 1295
imp 1296 89
imp 1297 89
imp 1203 1298
imp 1299 89
imp 1300 89
imp 371 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
= 239 1205
imp 1310 89
all 1311
imp 1312 89
+ 1210 142
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 1321 89
imp 1203 1322
imp 1323 89
imp 1324 89
imp 371 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1230 119
imp 1333 1334
all 1335
imp 539 1200
all 1337
all 1338
imp 1339 623
imp 1340 89
imp 1341 89
imp 371 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1339 572
imp 1351 89
imp 1352 89
imp 371 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 119
imp 1350 1362
all 1363
all 1364
spec 639 51 1235
spec 1365 51 1366
spec 1336 1 1367
spec 1335 51 1368
mp 1230 1369 1235
imp 102 385
imp 1116 1371
all 1372
imp 375 1200
all 1374
all 1375
imp 1376 1082
imp 1377 89
imp 1378 89
imp 371 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1376 442
imp 1388 89
imp 1389 89
imp 371 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
= 1030 1205
imp 1399 89
all 1400
imp 1401 89
+ 1210 261
= 17 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1402 1408
imp 1409 89
imp 1410 89
imp 1203 1411
imp 1412 89
imp 1413 89
imp 371 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1373 1422
imp 1398 1423
imp 939 1200
all 1425
all 1426
imp 1427 1015
imp 1428 89
imp 1429 89
imp 371 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 490 1200
all 1439
all 1440
imp 1441 1043
imp 1442 89
imp 1443 89
imp 371 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1193 1452
imp 1438 1453
all 1454
spec 1058 51 1235
spec 1455 0 1456
spec 1424 0 1457
spec 1093 51 1235
mp 1387 1458 1459
imp 1373 1121
imp 1121 1373
imp 1462 89
imp 1461 1463
spec 1186 0 1235
mp 1462 1235 1235
intro 1466
intro 1467
mp 1464 1465 1468
intro 1469
dne 1470
intro 1235
mp 1121 1471 1472
mp 1373 1460 1473
mp 1309 1370 1474
intro 1475
gen 1476
mp 1232 1284 1477
intro 1478
intro 1472
mp 1182 1235 1480
spec 1117 1 1235
mp 1116 1482 1235
intro 1483
intro 1484
gen 1485
intro 1486
mp 1183 1481 1487
intro 1488
gen 1489
mp 1187 1479 1490
intro 1491
= 1285 1151
imp 1493 89
all 1494
imp 1495 89
+ 1156 51
= 17 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
imp 1496 1502
imp 1503 89
imp 1504 89
imp 1148 1505
imp 1506 89
imp 1507 89
imp 371 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
= 239 1151
imp 1517 89
all 1518
imp 1519 89
+ 1156 142
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 1148 1529
imp 1530 89
imp 1531 89
imp 371 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1176 119
imp 1540 1541
all 1542
imp 539 1145
all 1544
all 1545
imp 1546 623
imp 1547 89
imp 1548 89
imp 371 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1546 572
imp 1558 89
imp 1559 89
imp 371 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 119
imp 1557 1569
all 1570
all 1571
spec 639 1128 1235
spec 1572 1128 1573
spec 1543 1 1574
spec 1542 51 1575
mp 1176 1576 1235
imp 1136 1117
all 1578
imp 1191 1145
all 1580
all 1581
= 356 1205
imp 1583 89
all 1584
imp 1585 89
+ 1210 0
= 17 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1586 1592
imp 1593 89
imp 1594 89
imp 1582 1595
imp 1596 89
imp 1597 89
imp 371 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1582 1219
imp 1607 89
imp 1608 89
imp 371 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
= 1030 1151
imp 1618 89
all 1619
imp 1620 89
+ 1156 261
= 17 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1621 1627
imp 1628 89
imp 1629 89
imp 1148 1630
imp 1631 89
imp 1632 89
imp 371 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1579 1641
imp 1617 1642
imp 939 1145
all 1644
all 1645
imp 1646 1015
imp 1647 89
imp 1648 89
imp 371 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 490 1145
all 1658
all 1659
imp 1660 1043
imp 1661 89
imp 1662 89
imp 371 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1138 1671
imp 1657 1672
all 1673
spec 1058 1128 1235
spec 1674 51 1675
spec 1643 0 1676
imp 1136 1371
all 1678
imp 1679 89
imp 375 1145
all 1681
all 1682
imp 1683 1082
imp 1684 89
imp 1685 89
imp 371 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1683 442
imp 1695 89
imp 1696 89
imp 371 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1680 1617
imp 1705 1706
imp 1660 524
imp 1708 89
imp 1709 89
imp 371 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1140 1718
imp 1657 1719
all 1720
spec 1064 1128 1235
spec 1721 0 1722
spec 1707 0 1723
spec 1093 1128 1235
mp 1694 1724 1725
= 1128 51
= 51 1128
= 1285 1128
imp 1729 89
all 1730
imp 1731 89
= 1285 5
imp 1733 89
all 1734
imp 1735 89
= 51 1
imp 1737 89
imp 1736 1738
spec 204 51 1235
spec 1739 1128 1740
spec 107 1128 1235
mp 1732 1741 1742
= 1 1128
refl 1128
law 1745
subst 1744 1128 51 1235 1746
mp 1728 1743 1747
intro 1748
* 1128 1
= 1750 0
imp 1751 89
all 1752
imp 1753 89
= 1750 1128
imp 1755 89
all 1756
imp 1757 89
spec 1678 1128 1235
spec 92 1128 1235
mp 1758 1759 1760
spec 102 1128 1235
mp 1754 1761 1762
mp 1727 1749 1763
intro 1764
mp 1680 1726 1765
mp 1606 1677 1766
imp 1579 1121
imp 1121 1579
imp 1769 89
imp 1768 1770
spec 1126 1128 1235
mp 1769 1235 1235
intro 1773
intro 1774
mp 1771 1772 1775
intro 1776
dne 1777
mp 1121 1778 1472
mp 1579 1767 1779
mp 1516 1577 1780
intro 1781
gen 1782
mp 1178 1492 1783
intro 1784
mp 1122 1235 1480
mp 1123 1786 1487
intro 1787
gen 1788
mp 1127 1785 1789
intro 1790
spec 1111 1 1235
spec 1110 51 1792
mp 1116 1793 1235
spec 97 1 1235
mp 97 1794 1795
intro 1796
gen 1797
mp 1118 1791 1798
intro 1799
= 5 0
imp 1801 89
= 17 1
imp 683 1803
imp 136 1804
spec 229 5 1235
spec 1805 1 1806
= 657 5
imp 1808 89
all 1809
imp 1810 89
imp 207 136
imp 1811 1812
spec 1101 5 1235
spec 1813 1 1814
mp 1098 1815 1235
mp 207 1816 1235
mp 123 1807 1817
spec 1101 1 1235
spec 1100 5 1819
mp 687 1820 1235
mp 1802 1821 1235
mp 219 1818 1822
mp 119 1235 1823
intro 1824
= 1 5
= 1 17
refl 5
law 1828
subst 1827 5 0 1235 1829
subst 119 0 5 1830 1235
intro 1831
= 48 17
imp 1833 89
all 1834
imp 1835 89
spec 1107 5 1235
subst 384 1 0 1235 1235
mp 1836 1837 1838
mp 1801 1832 1839
refl 1
law 1841
subst 1826 1 5 1840 1842
mp 119 1235 1843
intro 1844
mp 207 1825 1845
intro 1846
dne 1847
mp 119 1235 1848
intro 1849
subst 1826 1 0 1235 1842
subst 1803 0 1 1851 1235
intro 1852
spec 1107 1 1235
subst 687 5 0 1235 1235
mp 1106 1854 1855
mp 206 1853 1856
mp 119 1235 1857
intro 1858
mp 1802 1850 1859
intro 1860
dne 1861
intro 1862
intro 1863
gen 1864
gen 1865
mp 1112 1800 1866
intro 1867
spec 49 1 1235
* 0 5
= 1 1870
refl 48
law 1872
subst 1871 48 5 1235 1873
subst 1803 48 0 1869 1874
mp 1801 1235 1875
intro 1876
gen 1877
mp 1105 1235 1878
intro 1879
dne 1880
intro 1881
gen 1882
mp 1108 1868 1883
intro 1884
+ 163 1
= 1886 17
imp 1887 89
all 1888
imp 1889 89
= 128 163
imp 1891 89
all 1892
imp 1893 89
= 143 161
imp 1895 89
all 1896
imp 1897 89
= 162 5
imp 1899 89
all 1900
imp 1901 89
imp 1902 892
imp 1898 1903
+ 240 1
= 1905 17
imp 1906 89
all 1907
imp 1908 89
= 1905 5
imp 1910 89
all 1911
imp 1912 89
imp 123 1913
imp 1909 1914
all 1915
spec 140 17 1235
spec 1916 70 1917
spec 1904 5 1918
* 142 5
= 143 1920
imp 1921 89
all 1922
imp 1923 89
imp 648 1924
spec 678 17 1235
spec 1925 1 1926
= 0 1
imp 1928 89
imp 1929 648
imp 112 1930
spec 225 0 1235
spec 1931 1 1932
spec 112 1 1235
mp 112 1933 1934
refl 0
law 1936
subst 206 0 1 1235 1937
mp 206 1235 1938
intro 1939
mp 1929 1935 1940
mp 648 1927 1941
mp 1894 1919 1942
= 163 1
imp 1944 1902
spec 125 70 1235
spec 1945 5 1946
mp 1095 1947 1235
mp 1890 1943 1948
intro 1949
* 17 0
mul0 17
law 1952
= 163 657
refl 70
law 1955
subst 1954 1 0 1235 1956
subst 1944 1951 0 1953 1957
= 1 163
subst 1959 70 5 1235 1956
subst 1803 70 0 1958 1960
mp 1801 1235 1961
intro 1962
mp 207 1950 1963
mp 132 1235 1964
intro 1965
gen 1966
mp 1097 1235 1967
intro 1968
dne 1969
intro 1970
intro 1971
gen 1972
gen 1973
mp 1102 1885 1974
intro 1975
= 0 364
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 362 1981
imp 1982 89
= 0 300
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 298 1988
imp 1989 89
imp 587 386
all 1991
= 0 399
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 397 1997
imp 1998 89
imp 1992 1999
imp 1992 89
= 0 413
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
imp 412 2006
imp 2007 89
imp 2001 2008
imp 2009 89
imp 2000 2010
imp 2011 89
imp 1990 2012
imp 375 2013
all 2014
all 2015
imp 1983 89
imp 2016 2017
imp 2018 89
imp 2019 89
imp 1983 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
spec 1091 0 1235
* 51 0
s 2027
= 356 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 0
= 0 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
* 183 0
s 2042
= 7 2043
imp 2044 89
all 2045
imp 2046 89
* 1 2043
+ 2048 5
= 0 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2047 2054
imp 2055 89
* 391 0
s 2057
= 390 2058
imp 2059 89
all 2060
imp 2061 89
* 1 2058
+ 2063 6
= 0 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2062 2069
imp 2070 89
imp 1028 2071
= 7 2058
imp 2073 89
all 2074
imp 2075 89
+ 2063 5
= 0 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 1060 2084
imp 2085 89
imp 2072 2086
imp 2087 89
imp 2056 2088
imp 375 2089
all 2090
all 2091
imp 2041 89
imp 2092 2093
imp 2094 89
imp 2095 89
imp 2041 2096
imp 2097 89
spec 2023 0 1235
+ 51 0
= 2100 2028
spec 2030 0 1235
= 2100 1
= 1 2028
= 2028 208
mul0 51
law 2106
refl 2028
law 2108
subst 2105 2027 0 2107 2109
subst 2104 2028 51 2110 2109
add0 51
law 2112
subst 2103 51 2028 2111 2113
mp 2101 2102 2114
intro 2115
mp 2032 1235 2116
* 0 2028
+ 2118 0
= 0 2119
spec 2036 0 1235
= 1 2119
= 2119 1
+ 0 0
add0 0
law 2125
+ 1 0
= 2119 2127
= 2118 1
* 0 51
spec 49 51 1235
= 2118 48
refl 2118
law 2133
subst 2132 2028 51 2110 2134
subst 2129 2130 0 2131 2135
refl 2119
law 2137
subst 2128 2118 0 2136 2138
subst 2123 2124 0 2126 2139
subst 2122 2119 0 2140 2138
mp 2120 2121 2141
intro 2142
mp 2038 2117 2143
intro 2144
mp 2041 1235 2145
= 184 17
imp 2147 89
all 2148
imp 2149 89
spec 196 5 1235
= 2 17
imp 2152 89
all 2153
imp 2154 89
= 429 0
imp 2156 89
all 2157
imp 2158 89
= 429 5
imp 2160 89
all 2161
imp 2162 89
imp 112 2163
imp 2159 2164
= 239 17
imp 2166 89
all 2167
imp 2168 89
= 239 5
imp 2170 89
all 2171
imp 2172 89
imp 123 2173
imp 2169 2174
all 2175
spec 140 6 1235
spec 2176 0 2177
spec 2165 5 2178
mp 375 2179 1235
spec 112 5 1235
mp 2155 2180 2181
mp 2150 2151 2182
intro 2183
dne 2184
intro 2185
intro 2186
gen 2187
gen 2188
mp 2092 1235 2189
mp 2041 2190 2145
intro 2191
mp 2095 2146 2192
intro 2193
mp 2098 2099 2194
intro 2195
mp 2025 2026 2196
intro 2197
gen 2198
mp 1094 1976 2199
intro 2200
s 376
= 184 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 553
all 2207
all 2208
s 241
* 2210 5
s 2211
= 239 2212
imp 2213 89
all 2214
imp 2215 89
* 1 2212
+ 2217 142
= 17 2218
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
imp 2216 2223
imp 2224 89
imp 2225 89
imp 2209 2226
imp 2227 89
imp 2228 89
imp 371 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
s 491
= 184 2238
imp 2239 89
all 2240
imp 2241 89
v n10
= 59 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 386
all 2248
imp 2249 406
imp 2249 89
imp 2251 420
imp 2252 89
imp 2250 2253
imp 2254 89
imp 307 2255
imp 2242 2256
all 2257
all 2258
+ 241 1
s 486
* 2261 5
s 2262
= 2260 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 240
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2259 2277
imp 2278 89
imp 2279 89
imp 371 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
= 7 737
imp 2289 89
all 2290
imp 2291 89
* 1 737
+ 2293 5
= 485 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2292 2299
imp 2300 89
imp 2301 307
imp 2242 2302
all 2303
all 2304
imp 2305 89
imp 2276 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
s 2202
* 2314 5
s 2315
= 429 2316
imp 2317 89
all 2318
imp 2319 89
* 1 2316
+ 2321 127
= 17 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
imp 2320 2327
imp 2328 89
s 540
= 184 2330
imp 2331 89
all 2332
imp 2333 89
imp 859 307
imp 2334 2335
all 2336
all 2337
imp 2338 89
imp 2329 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
= 540 947
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 945 2352
imp 2353 89
imp 2354 307
imp 939 2355
all 2356
all 2357
imp 2358 89
imp 935 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
all 2367
all 2368
spec 970 5 1235
spec 2369 1 2370
spec 968 261 2371
spec 2347 17 2372
v n11
= 59 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 386
all 2379
imp 2380 406
imp 2380 89
imp 2382 420
imp 2383 89
imp 2381 2384
imp 2385 89
imp 307 2386
imp 2334 2387
all 2388
all 2389
+ 486 1
= 2391 2316
imp 2392 89
all 2393
imp 2394 89
+ 2321 485
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 89
imp 2390 2404
imp 2405 89
imp 2406 89
imp 371 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
s 2243
= 184 2416
imp 2417 89
all 2418
imp 2419 89
v n12
= 59 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 386
all 2426
imp 2427 406
imp 2427 89
imp 2429 420
imp 2430 89
imp 2428 2431
imp 2432 89
imp 307 2433
imp 2420 2434
all 2435
all 2436
+ 2202 1
s 2238
* 2439 5
s 2440
= 2438 2441
imp 2442 89
all 2443
imp 2444 89
* 1 2441
+ 2446 376
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2445 2452
imp 2453 89
imp 2454 89
imp 2437 2455
imp 2456 89
imp 2457 89
imp 371 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 380 385
imp 495 2467
all 2468
+ 2210 1
= 2470 2263
imp 2471 89
all 2472
imp 2473 89
+ 2268 241
= 17 2475
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
imp 2474 2480
imp 2481 89
imp 2469 2482
imp 2469 89
imp 2484 2276
imp 2485 89
imp 2483 2486
imp 2487 89
= 127 364
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 362 2493
imp 2494 89
= 240 300
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 298 2500
imp 2501 89
= 240 399
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
imp 397 2507
imp 2508 89
imp 2380 2509
= 240 413
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 412 2515
imp 2516 89
imp 2382 2517
imp 2518 89
imp 2510 2519
imp 2520 89
imp 2502 2521
imp 2334 2522
all 2523
all 2524
= 127 2396
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2395 2530
imp 2531 89
imp 2532 89
imp 2525 2533
imp 2534 89
imp 2535 89
imp 2495 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
spec 2464 5 1235
spec 2539 1 1235
* 51 127
s 2544
= 356 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 0
= 142 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
= 356 486
imp 2559 89
all 2560
imp 2561 89
= 356 2202
imp 2563 89
all 2564
imp 2565 89
* 51 142
s 2567
= 7 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 5
= 240 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
* 51 17
s 2582
= 7 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 5
= 127 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2581 2596
imp 2566 2597
spec 2304 0 1235
spec 2598 0 2599
spec 460 240 1235
mp 2562 2600 2601
mp 2558 2602 1235
mp 371 1235 2603
= 5 376
imp 2605 89
= 184 491
imp 2607 89
all 2608
imp 2609 89
* 391 240
s 2611
= 390 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 6
= 485 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
+ 391 1
= 2626 2238
imp 2627 89
all 2628
imp 2629 89
= 1030 2330
imp 2631 89
all 2632
imp 2633 89
* 1029 485
s 2635
= 7 2636
imp 2637 89
all 2638
imp 2639 89
* 1 2636
+ 2641 5
= 376 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2640 2647
imp 2648 89
* 1029 142
s 2650
= 7 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 5
= 240 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2649 2664
imp 2634 2665
imp 954 2301
imp 2420 2667
all 2668
spec 2669 6 1235
spec 2666 208 2670
= 1030 6
imp 2672 89
all 2673
imp 2674 89
imp 2163 2675
spec 190 6 1235
spec 2676 376 2677
mp 2610 2678 1235
mp 2630 2671 2679
imp 2249 2625
= 7 2612
imp 2682 89
all 2683
imp 2684 89
+ 2617 5
= 485 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
imp 2251 2693
imp 2694 89
imp 2681 2695
= 429 540
imp 2697 89
all 2698
imp 2699 89
* 261 485
s 2701
= 7 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 5
= 376 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2378 592
all 2716
= 390 2636
imp 2718 89
all 2719
imp 2720 89
+ 2641 6
= 376 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2717 2729
imp 2717 89
imp 2731 2649
imp 2732 89
imp 2730 2733
imp 2734 89
imp 2715 2735
imp 2700 2736
= 184 2243
imp 2738 89
all 2739
imp 2740 89
* 391 376
s 2742
= 390 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 6
= 491 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2427 2756
= 7 2743
imp 2758 89
all 2759
imp 2760 89
+ 2748 5
= 491 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2761 2767
imp 2768 89
imp 2429 2769
imp 2770 89
imp 2757 2771
imp 2772 89
imp 954 2773
imp 2741 2774
all 2775
spec 2776 5 1235
spec 2737 1 2777
mp 2610 2778 1235
all 2669
s 2374
= 184 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 987
all 2786
all 2787
= 429 2330
imp 2789 89
all 2790
imp 2791 89
imp 348 2715
imp 2792 2793
imp 2788 2794
s 2421
= 184 2796
imp 2797 89
all 2798
imp 2799 89
* 183 540
s 2801
= 7 2802
imp 2803 89
all 2804
imp 2805 89
* 1 2802
+ 2807 5
= 2243 2808
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 2806 2813
imp 2814 89
imp 2815 954
imp 2800 2816
all 2817
all 2818
imp 2301 954
imp 2420 2820
imp 2819 2821
all 2822
* 183 2243
s 2824
= 7 2825
imp 2826 89
all 2827
imp 2828 89
* 1 2825
+ 2830 5
= 2374 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
imp 2829 2836
imp 2837 89
imp 2838 986
imp 844 2839
all 2840
all 2841
imp 859 986
imp 994 2843
imp 2842 2844
all 2845
all 2846
* 183 2374
s 2848
= 7 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 5
= 2421 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
= 2243 852
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
imp 850 2867
imp 2868 89
imp 2862 2869
imp 844 2870
all 2871
all 2872
= 491 900
imp 2874 89
all 2875
imp 2876 89
imp 2877 89
imp 898 2878
imp 2879 89
imp 2880 2815
imp 994 2881
imp 2873 2882
all 2883
all 2884
all 2885
* 183 2421
s 2887
= 7 2888
imp 2889 89
all 2890
imp 2891 89
v n13
* 1 2888
+ 2894 5
= 2893 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2892 2900
imp 2901 89
imp 2902 859
imp 844 2903
all 2904
all 2905
imp 1001 2838
imp 994 2907
imp 2906 2908
all 2909
all 2910
all 2911
all 2912
v n14
= 2914 979
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 977 2919
imp 2920 89
imp 2921 859
imp 844 2922
all 2923
all 2924
= 2421 852
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 850 2930
imp 2931 89
imp 1001 2932
imp 994 2933
imp 2925 2934
all 2935
all 2936
all 2937
all 2938
all 2939
spec 1010 240 1235
spec 2940 142 2941
spec 2913 127 2942
spec 2886 17 2943
spec 2847 2202 2944
spec 2823 5 2945
spec 2795 1 2946
mp 2780 2947 1235
mp 2242 2948 1235
mp 307 2949 1235
mp 2301 2779 2950
mp 2681 1235 1235
intro 2952
intro 2953
mp 2696 2951 2954
intro 2955
dne 2956
mp 2249 2957 1235
mp 2625 2680 2958
intro 2959
mp 2250 1235 2960
spec 2666 1 2670
mp 2630 2962 2679
mp 2694 1235 1235
intro 2964
intro 2965
mp 2696 2951 2966
intro 2967
dne 2968
mp 2251 2969 1235
mp 2693 2963 2970
intro 2971
mp 2252 2961 2972
intro 2973
intro 2974
= 25 491
imp 2976 89
all 2977
imp 2978 89
imp 1803 89
imp 2980 2163
imp 136 2981
spec 225 5 1235
spec 2982 376 2983
= 429 6
imp 2985 89
all 2986
imp 2987 89
imp 2988 136
spec 671 5 1235
spec 2989 376 2990
mp 2242 2991 1235
mp 2979 2984 2992
mp 2606 2993 1235
mp 2610 2975 2994
mp 2255 1235 2995
intro 2996
imp 2378 1179
all 2998
* 389 142
s 3000
= 2626 3001
imp 3002 89
all 3003
imp 3004 89
* 1 3001
+ 3006 183
= 240 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3005 3012
imp 3013 89
imp 2999 3014
imp 2999 89
= 184 3001
imp 3017 89
all 3018
imp 3019 89
+ 3006 17
= 240 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3016 3028
imp 3029 89
imp 3015 3030
imp 3031 89
subst 1827 5 376 1235 1829
imp 2247 385
imp 2378 3034
all 3035
s 2330
* 3037 142
s 3038
= 390 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 6
= 240 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
imp 3036 3052
imp 3036 89
= 7 3039
imp 3055 89
all 3056
imp 3057 89
+ 3044 5
= 240 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3058 3064
imp 3065 89
imp 3054 3066
imp 3067 89
imp 3053 3068
imp 3069 89
* 2238 127
s 3071
= 7 3072
imp 3073 89
all 3074
imp 3075 89
* 1 3072
+ 3077 5
= 142 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 3076 3083
imp 3084 89
= 2438 3072
imp 3086 89
all 3087
imp 3088 89
+ 3077 376
= 142 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3089 3095
imp 3096 89
+ 2238 1
* 2330 142
s 3099
= 3098 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 491
= 240 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
= 7 3100
imp 3114 89
all 3115
imp 3116 89
+ 3105 5
= 240 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3117 3123
imp 3124 89
= 376 1
imp 3125 3126
imp 3113 3127
* 2416 240
s 3129
= 184 3130
imp 3131 89
all 3132
imp 3133 89
* 1 3130
+ 3135 17
= 485 3136
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
imp 3134 3141
imp 3142 89
= 7 3130
imp 3144 89
all 3145
imp 3146 89
+ 3135 5
= 485 3148
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
imp 3147 3153
imp 3154 89
imp 3155 119
imp 3143 3156
all 3157
= 184 2702
imp 3159 89
all 3160
imp 3161 89
+ 2707 17
= 376 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
imp 2715 119
imp 3170 3171
all 3172
all 3173
= 491 329
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 327 3179
imp 3180 89
= 491 341
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
imp 340 3186
imp 3187 89
imp 3188 119
imp 3181 3189
all 3190
all 3191
all 3192
spec 354 127 1235
spec 3193 17 3194
spec 3174 376 3195
spec 3158 485 3196
spec 3128 1 3197
* 2238 240
s 3199
= 2438 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 376
= 485 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
= 3098 2238
imp 3214 89
all 3215
imp 3216 89
+ 2330 1
= 3218 2330
imp 3219 89
all 3220
imp 3221 89
* 2330 485
s 3223
= 7 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 5
= 376 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
imp 3237 3125
imp 3222 3238
spec 2669 376 1235
spec 3239 485 3240
spec 107 2202 1235
mp 3217 3241 3242
mp 3213 3243 1235
mp 3097 3198 3244
= 184 777
imp 3246 89
all 3247
imp 3248 89
* 1 777
+ 3250 17
= 240 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
subst 3258 5 376 1235 1235
mp 3085 3245 3259
subst 3070 485 1 3260 1235
subst 3032 376 5 3033 3261
mp 2255 1235 3262
intro 3263
mp 2606 2997 3264
intro 3265
dne 3266
intro 3267
intro 3268
gen 3269
gen 3270
mp 2259 1235 3271
mp 2276 3272 1235
intro 3273
mp 2279 2604 3274
intro 3275
mp 2282 2543 3276
intro 3277
mp 2541 2542 3278
intro 3279
intro 3280
mp 2469 1235 1235
intro 3282
dne 3283
intro 3284
mp 2483 1235 3285
mp 2485 3286 1472
intro 3287
mp 2488 3281 3288
intro 3289
mp 2305 1235 1235
intro 3291
intro 3292
mp 2307 1235 3293
intro 3294
dne 3295
mp 2305 3290 3296
intro 3297
mp 2276 1235 1235
intro 3299
intro 3300
mp 2307 1235 3301
intro 3302
dne 3303
mp 2276 3298 3304
intro 3305
mp 2308 3306 1235
mp 2466 1235 3307
intro 3308
gen 3309
mp 2310 1235 3310
intro 3311
dne 3312
mp 2415 1235 3313
intro 3314
gen 3315
mp 2313 2373 3316
intro 3317
dne 3318
intro 3319
mp 935 1235 1235
intro 3321
intro 3322
mp 1016 1235 3323
intro 3324
dne 3325
mp 935 3320 3326
intro 3327
mp 1014 1235 1235
intro 3329
intro 3330
mp 1016 1235 3331
intro 3332
dne 3333
mp 1014 3328 3334
intro 3335
mp 1017 1235 1235
intro 3337
intro 3338
mp 1019 1235 3339
intro 3340
dne 3341
mp 1017 3336 3342
intro 3343
mp 371 1235 1235
intro 3345
intro 3346
mp 1019 1235 3347
intro 3348
dne 3349
mp 371 3344 3350
intro 3351
mp 1020 3352 1235
mp 2288 1235 3353
intro 3354
gen 3355
mp 1022 1235 3356
intro 3357
dne 3358
mp 2237 1235 3359
intro 3360
gen 3361
mp 1025 1235 3362
intro 3363
dne 3364
intro 3365
intro 3366
gen 3367
gen 3368
gen 3369
mp 1065 2201 3370
intro 3371
+ 508 1
= 3373 2212
imp 3374 89
all 3375
imp 3376 89
+ 2217 238
= 17 3378
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
imp 3377 3383
imp 3384 89
imp 3385 89
imp 2209 3386
imp 3387 89
imp 3388 89
imp 371 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 2482 89
imp 2259 3398
imp 3399 89
imp 3400 89
imp 371 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 2482 2306
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
spec 2347 183 2372
+ 2261 1
= 3418 2316
imp 3419 89
all 3420
imp 3421 89
+ 2321 486
= 17 3423
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
imp 3422 3428
imp 3429 89
imp 3430 89
imp 2390 3431
imp 3432 89
imp 3433 89
imp 371 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
+ 2314 1
= 3443 2441
imp 3444 89
all 3445
imp 3446 89
+ 2446 2202
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 89
imp 2437 3456
imp 3457 89
imp 3458 89
imp 371 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
= 127 3423
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3422 3472
imp 3473 89
imp 3474 89
imp 2525 3475
imp 3476 89
imp 3477 89
imp 2495 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
spec 3465 5 1235
spec 3481 1 1235
mp 2482 3272 1235
intro 3486
mp 3400 2604 3487
intro 3488
mp 3403 3485 3489
intro 3490
mp 3483 3484 3491
intro 3492
intro 3493
mp 2483 1235 1472
mp 2485 3495 3285
intro 3496
mp 2488 3494 3497
intro 3498
mp 3410 1235 3293
intro 3500
dne 3501
mp 2305 3499 3502
intro 3503
mp 2482 1235 1235
intro 3505
intro 3506
mp 3410 1235 3507
intro 3508
dne 3509
mp 2482 3504 3510
intro 3511
mp 3411 3512 1235
mp 3467 1235 3513
intro 3514
gen 3515
mp 3413 1235 3516
intro 3517
dne 3518
mp 3442 1235 3519
intro 3520
gen 3521
mp 3416 3417 3522
intro 3523
dne 3524
intro 3525
mp 935 3526 3326
intro 3527
mp 1014 3528 3334
intro 3529
mp 1017 3530 3342
intro 3531
mp 371 3532 3350
intro 3533
mp 1020 3534 1235
mp 3409 1235 3535
intro 3536
gen 3537
mp 1022 1235 3538
intro 3539
dne 3540
mp 3397 1235 3541
intro 3542
gen 3543
mp 1025 1235 3544
intro 3545
dne 3546
intro 3547
intro 3548
gen 3549
gen 3550
gen 3551
mp 1059 3372 3552
intro 3553
* 261 376
s 3555
= 7 3556
imp 3557 89
all 3558
imp 3559 89
* 1 3556
+ 3561 5
= 491 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 3560 3567
imp 3568 89
imp 3569 89
all 3570
imp 986 89
all 3572
imp 3573 89
= 2243 300
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 298 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
all 3584
spec 483 485 1235
spec 3585 240 3586
spec 3574 5 3587
= 184 3556
imp 3589 89
all 3590
imp 3591 89
+ 3561 17
= 491 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3592 3598
imp 3599 89
* 238 491
s 3601
= 7 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 5
= 540 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
= 184 740
imp 3616 89
all 3617
imp 3618 89
* 1 740
+ 3620 17
= 485 3621
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
imp 3619 3626
imp 3627 89
= 7 740
imp 3629 89
all 3630
imp 3631 89
+ 3620 5
= 485 3633
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 3632 3638
imp 3639 89
* 238 485
s 3641
= 184 3642
imp 3643 89
all 3644
imp 3645 89
* 1 3642
+ 3647 17
= 376 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3646 3653
imp 3654 89
= 7 3642
imp 3656 89
all 3657
imp 3658 89
+ 3647 5
= 376 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 3667 119
imp 3655 3668
* 241 376
s 3670
= 184 3671
imp 3672 89
all 3673
imp 3674 89
* 1 3671
+ 3676 17
= 491 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3675 3682
imp 3683 89
= 7 3671
imp 3685 89
all 3686
imp 3687 89
+ 3676 5
= 491 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 119
imp 3684 3697
all 3698
* 261 491
s 3700
= 184 3701
imp 3702 89
all 3703
imp 3704 89
* 1 3701
+ 3706 17
= 540 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3705 3712
imp 3713 89
= 7 3701
imp 3715 89
all 3716
imp 3717 89
+ 3706 5
= 540 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 119
imp 3714 3727
all 3728
all 3729
= 2243 329
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 327 3735
imp 3736 89
= 2243 341
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 340 3742
imp 3743 89
imp 3744 119
imp 3737 3745
all 3746
all 3747
all 3748
spec 354 240 1235
spec 3749 142 3750
spec 3730 17 3751
spec 3699 1 3752
spec 3669 5 3753
= 429 142
imp 3755 89
all 3756
imp 3757 89
= 239 240
imp 3759 89
all 3760
imp 3761 89
imp 3615 3667
imp 3762 3763
imp 939 2816
all 3765
spec 3766 17 1235
spec 3764 1 3767
mp 3758 3768 1235
mp 3569 3769 1235
mp 3640 3754 3770
mp 3628 3771 1235
subst 3615 1 5 3772 1235
mp 3600 1235 3773
intro 3774
gen 3775
mp 3571 3588 3776
intro 3777
dne 3778
intro 3779
intro 3780
intro 3781
gen 3782
gen 3783
gen 3784
gen 3785
gen 3786
gen 3787
gen 3788
mp 1011 3554 3789
intro 3790
imp 728 687
imp 648 3792
all 3793
+ 240 17
+ 3795 1
= 3796 5
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 3794 3801
imp 3802 89
imp 3803 89
imp 648 3804
imp 3805 89
imp 3806 89
all 3807
+ 485 127
+ 3809 1
= 3810 5
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 690 3815
imp 3816 89
imp 3817 89
imp 648 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
spec 700 128 1235
spec 3823 5 3824
imp 986 307
imp 539 3826
all 3827
all 3828
imp 3829 89
imp 622 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 954 907
imp 939 3839
all 3840
all 3841
imp 3842 89
all 3843
= 8 240
imp 3845 89
all 3846
imp 3847 89
imp 3848 687
imp 648 3849
all 3850
+ 485 1
= 3852 5
imp 3853 89
all 3854
imp 3855 89
imp 986 907
imp 539 3857
all 3858
all 3859
imp 3860 89
all 3861
imp 3862 89
imp 3856 3863
imp 3851 3864
imp 648 3865
+ 376 1
= 3867 5
imp 3868 89
all 3869
imp 3870 89
imp 2815 907
imp 844 3872
all 3873
all 3874
imp 3875 89
all 3876
imp 3877 89
imp 3871 3878
imp 690 3879
imp 648 3880
all 3881
+ 491 1
= 3883 5
imp 3884 89
all 3885
imp 3886 89
= 2374 852
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 850 3892
imp 3893 89
imp 3894 907
imp 844 3895
all 3896
all 3897
imp 3898 89
all 3899
imp 3900 89
imp 3887 3901
imp 690 3902
imp 648 3903
all 3904
all 3905
spec 920 142 1235
spec 3906 127 3907
spec 3882 17 3908
spec 3866 1 3909
mp 648 3910 1235
mp 3794 3911 1235
= 1905 3795
imp 3913 89
all 3914
imp 3915 89
= 3852 3809
imp 3917 89
all 3918
imp 3919 89
imp 3814 3856
imp 3920 3921
= 3867 17
imp 3923 89
all 3924
imp 3925 89
imp 123 3871
imp 3926 3927
all 3928
+ 142 5
spec 140 142 1235
spec 3929 3930 3931
spec 3922 1 3932
= 3930 3930
spec 3914 5 1235
refl 3930
law 3936
mp 3934 3935 3937
intro 3938
mp 3916 3933 3939
mp 3800 3940 1235
mp 1913 3912 3941
* 486 5
s 3943
= 2260 3944
imp 3945 89
all 3946
imp 3947 89
* 1 3944
+ 3949 240
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3948 3955
imp 3956 89
imp 2815 307
imp 2610 3958
all 3959
all 3960
imp 3961 89
imp 3957 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
* 241 127
s 3971
= 239 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 142
= 5 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
= 142 2294
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 2292 3990
imp 3991 89
= 127 2294
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 2292 3997
imp 3998 89
imp 3992 3999
imp 539 4000
all 4001
all 4002
imp 4003 89
imp 3985 4004
imp 4005 89
imp 4006 89
all 4007
imp 3848 384
imp 648 4009
all 4010
= 8 485
imp 4012 89
all 4013
imp 4014 89
imp 4015 591
imp 648 4016
all 4017
* 486 142
s 4019
= 184 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 17
= 5 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
= 240 852
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
imp 850 4038
imp 4039 89
imp 4040 866
imp 2610 4041
all 4042
all 4043
imp 4044 89
imp 4033 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 683 4050
imp 4018 4051
imp 830 4052
imp 683 587
imp 648 4054
all 4055
= 5 3621
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 3619 4061
imp 4062 89
= 485 947
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 945 4068
imp 4069 89
= 127 947
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 945 4075
imp 4076 89
imp 4070 4077
imp 844 4078
all 4079
all 4080
imp 4081 89
imp 4063 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 728 4087
imp 4056 4088
imp 724 4089
all 4090
spec 882 1 1235
spec 881 5 4092
spec 4091 127 4093
spec 4053 17 4094
mp 644 4095 1235
mp 4011 4096 1235
= 3810 17
imp 4098 89
all 4099
imp 4100 89
= 128 3809
imp 4102 89
all 4103
imp 4104 89
+ 376 142
= 143 4106
imp 4107 89
all 4108
imp 4109 89
+ 4106 1
= 4111 5
imp 4112 89
all 4113
imp 4114 89
imp 4115 892
imp 4110 4116
spec 1916 3795 1917
spec 4117 5 4118
+ 17 240
= 4120 3795
spec 4103 240 1235
+ 1 127
= 128 4123
spec 15 17 1235
spec 4124 240 4125
mp 4121 4122 4126
intro 4127
mp 4105 4119 4128
mp 4101 4129 1235
mp 132 4097 4130
* 2202 5
s 4132
= 2391 4133
imp 4134 89
all 4135
imp 4136 89
* 1 4133
+ 4138 485
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4137 4144
imp 4145 89
= 184 540
imp 4147 89
all 4148
imp 4149 89
imp 2838 307
imp 4150 4151
all 4152
all 4153
imp 4154 89
imp 4146 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
spec 4161 1 1235
imp 986 3999
imp 539 4165
all 4166
all 4167
imp 4168 89
imp 3985 4169
imp 4170 89
spec 3965 17 1235
mp 3985 1235 1235
= 429 491
imp 4174 89
all 4175
imp 4176 89
= 240 2708
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 2706 4182
imp 4183 89
= 142 2708
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 2706 4189
imp 4190 89
imp 4184 4191
imp 4177 4192
= 240 947
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 945 4198
imp 4199 89
imp 4070 4200
imp 4150 4201
all 4202
spec 4203 5 1235
spec 4193 1 4204
mp 539 4205 1235
* 261 540
s 4207
= 7 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 5
= 2243 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
imp 4221 4184
imp 4177 4222
imp 2838 4070
imp 4150 4224
all 4225
spec 4226 5 1235
spec 4223 1 4227
mp 539 4228 1235
mp 986 4229 1235
mp 3992 4206 4230
intro 4231
intro 4232
gen 4233
gen 4234
mp 4168 4173 4235
intro 4236
mp 4171 4172 4237
intro 4238
mp 3967 4164 4239
intro 4240
intro 4241
mp 4003 1235 1235
intro 4243
intro 4244
mp 4005 1235 4245
intro 4246
dne 4247
mp 4003 4242 4248
intro 4249
intro 4173
intro 4251
mp 4005 1235 4252
intro 4253
dne 4254
mp 3985 4250 4255
intro 4256
mp 4006 4257 1235
mp 4163 1235 4258
intro 4259
gen 4260
mp 4008 4131 4261
intro 4262
dne 4263
mp 3970 1235 4264
intro 4265
gen 4266
mp 3844 3942 4267
intro 4268
dne 4269
intro 4270
mp 3800 1235 1235
intro 4272
intro 4273
mp 3802 1235 4274
intro 4275
dne 4276
mp 3800 4271 4277
intro 4278
mp 3794 1235 1235
intro 4280
intro 4281
mp 3802 1235 4282
intro 4283
dne 4284
mp 3794 4279 4285
intro 4286
mp 3803 1235 1235
intro 4288
intro 4289
mp 3805 1235 4290
intro 4291
dne 4292
mp 3803 4287 4293
intro 4294
mp 648 1235 1235
intro 4296
intro 4297
mp 3805 1235 4298
intro 4299
dne 4300
mp 648 4295 4301
intro 4302
mp 3806 4303 1235
mp 3838 1235 4304
intro 4305
gen 4306
mp 3808 3825 4307
intro 4308
dne 4309
gen 4310
gen 4311
gen 4312
gen 4313
mp 971 3791 4314
intro 4315
= 184 142
imp 4317 89
all 4318
imp 4319 89
imp 954 3999
imp 4320 4321
all 4322
all 4323
imp 4324 89
all 4325
imp 4326 89
imp 683 4327
all 4328
= 25 17
imp 4330 89
all 4331
imp 4332 89
spec 4328 5 1235
spec 107 5 1235
mp 4333 4334 4335
intro 4336
= 184 238
imp 4338 89
all 4339
imp 4340 89
imp 4341 4321
all 4342
all 4343
imp 4344 89
all 4345
imp 4346 89
imp 775 4347
imp 4328 4348
all 4349
imp 375 908
all 4351
all 4352
imp 4353 89
all 4354
imp 4355 89
imp 2155 4356
ind 4328
imp 2301 1990
imp 375 4359
all 4360
all 4361
spec 4354 0 1235
mp 4362 4363 2189
intro 4364
intro 4365
mp 4357 4358 4366
mp 683 1235 1235
= 184 241
imp 4369 89
all 4370
imp 4371 89
imp 986 866
imp 4372 4373
all 4374
all 4375
imp 4376 89
all 4377
imp 4378 89
imp 2715 89
all 4380
imp 954 89
all 4382
imp 4383 89
= 540 300
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 298 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
all 4394
spec 483 240 1235
spec 4395 142 4396
spec 4384 5 4397
imp 2815 4077
imp 490 4399
all 4400
all 4401
imp 4402 89
all 4403
imp 4404 89
* 238 240
s 4406
= 184 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 17
= 5 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4200 4077
imp 939 4421
all 4422
all 4423
imp 4424 89
imp 4420 4425
imp 4426 89
imp 4427 89
all 4428
= 356 240
imp 4430 89
all 4431
imp 4432 89
imp 3848 1069
imp 648 4434
all 4435
* 241 485
s 4437
= 184 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 17
= 5 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
= 485 979
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 977 4456
imp 4457 89
= 127 979
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
imp 977 4463
imp 4464 89
imp 4458 4465
imp 539 4466
all 4467
all 4468
imp 4469 89
imp 4451 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 3848 4475
imp 4436 4476
imp 4433 4477
= 356 485
imp 4479 89
all 4480
imp 4481 89
imp 683 380
imp 648 4483
all 4484
= 5 3593
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 3592 4490
imp 4491 89
= 376 2808
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 2806 4497
imp 4498 89
= 127 2808
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 2806 4504
imp 4505 89
imp 4499 4506
imp 844 4507
all 4508
all 4509
imp 4510 89
imp 4492 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4015 4516
imp 4485 4517
imp 4482 4518
all 4519
= 491 852
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
imp 850 4525
imp 4526 89
imp 4527 866
imp 844 4528
all 4529
all 4530
imp 4531 89
imp 840 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 683 4537
imp 833 4538
imp 830 4539
all 4540
all 4541
spec 882 5 1235
spec 4542 127 4543
spec 4520 17 4544
spec 4478 1 4545
mp 724 4546 1235
= 8 376
imp 4548 89
all 4549
imp 4550 89
imp 4551 1069
imp 648 4552
spec 4553 1 1235
mp 648 4554 1235
= 143 485
imp 4556 89
all 4557
imp 4558 89
= 25 240
imp 4560 89
all 4561
imp 4562 89
imp 1913 123
imp 4563 4564
spec 140 1 1235
spec 139 127 4566
spec 4565 240 4567
mp 728 4568 1235
mp 4559 4569 1235
mp 4015 4555 4570
intro 4571
intro 4572
gen 4573
mp 731 4547 4574
= 3867 142
imp 4576 89
all 4577
imp 4578 89
imp 3887 123
imp 2979 4580
spec 139 485 4566
spec 4581 127 4582
* 238 376
s 4584
= 7 4585
imp 4586 89
all 4587
imp 4588 89
* 1 4585
+ 4590 5
= 491 4591
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
imp 4589 4596
imp 4597 89
= 8 491
imp 4599 89
all 4600
imp 4601 89
imp 4598 4602
= 8 540
imp 4604 89
all 4605
imp 4606 89
imp 986 4607
all 4608
= 8 2243
imp 4610 89
all 4611
imp 4612 89
imp 3581 4613
all 4614
all 4615
spec 887 485 1235
spec 4616 240 4617
spec 4609 17 4618
spec 4603 1 4619
mp 2715 4620 1235
mp 4551 4583 4621
mp 4579 4622 1235
mp 728 4575 4623
imp 2838 4465
imp 2206 4625
all 4626
all 4627
imp 4628 89
all 4629
imp 4630 89
spec 4629 1 1235
= 5 240
imp 4633 89
= 429 376
imp 4635 89
all 4636
imp 4637 89
= 485 3719
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 3718 4643
imp 4644 89
= 142 3719
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 3718 4650
imp 4651 89
imp 4645 4652
imp 4638 4653
= 240 2808
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
imp 2806 4659
imp 4660 89
imp 4499 4661
imp 2610 4662
all 4663
spec 4664 5 1235
spec 4654 1 4665
mp 939 4666 1235
* 261 2243
s 4668
= 7 4669
imp 4670 89
all 4671
imp 4672 89
* 1 4669
+ 4674 5
= 2374 4675
imp 4676 89
all 4677
imp 4678 89
imp 4679 89
imp 4673 4680
imp 4681 89
imp 4682 4645
imp 4638 4683
imp 2862 4499
imp 2610 4685
all 4686
spec 4687 5 1235
spec 4684 1 4688
mp 939 4689 1235
mp 2815 4690 1235
mp 4200 4667 4691
intro 4692
= 25 485
imp 4694 89
all 4695
imp 4696 89
spec 2982 240 2983
spec 2989 240 2990
mp 490 4699 1235
mp 4697 4698 4700
mp 4634 4701 1235
mp 939 4693 4702
mp 4077 1235 4703
intro 4704
* 6 491
s 4706
= 184 4707
imp 4708 89
all 4709
imp 4710 89
* 1 4707
+ 4712 17
= 142 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4711 4718
imp 4719 89
subst 1827 5 240 1235 1829
* 486 540
s 4722
= 7 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 5
= 2243 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
* 2202 491
s 4737
= 7 4738
imp 4739 89
all 4740
imp 4741 89
* 1 4738
+ 4743 5
= 142 4744
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 4742 4749
imp 4750 89
= 239 4723
imp 4752 89
all 4753
imp 4754 89
+ 4728 142
= 2243 4756
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
imp 4755 4761
imp 4762 89
* 2202 2243
s 4764
= 2260 4765
imp 4766 89
all 4767
imp 4768 89
* 1 4765
+ 4770 240
= 2374 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
imp 4769 4776
imp 4777 89
= 7 4765
imp 4779 89
all 4780
imp 4781 89
+ 4770 5
= 2374 4783
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
imp 4782 4788
imp 4789 89
= 142 1
imp 4790 4791
imp 4778 4792
* 2238 2374
s 4794
= 184 4795
imp 4796 89
all 4797
imp 4798 89
* 1 4795
+ 4800 17
= 2421 4801
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 4799 4806
imp 4807 89
= 7 4795
imp 4809 89
all 4810
imp 4811 89
+ 4800 5
= 2421 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4812 4818
imp 4819 89
imp 4820 119
imp 4808 4821
all 4822
* 261 2421
s 4824
= 184 4825
imp 4826 89
all 4827
imp 4828 89
* 1 4825
+ 4830 17
= 2893 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4829 4836
imp 4837 89
= 7 4825
imp 4839 89
all 4840
imp 4841 89
+ 4830 5
= 2893 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 119
imp 4838 4851
all 4852
all 4853
= 2914 329
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
imp 327 4859
imp 4860 89
= 2914 341
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 340 4866
imp 4867 89
imp 4868 119
imp 4861 4869
all 4870
all 4871
all 4872
spec 354 540 1235
spec 4873 491 4874
spec 4854 240 4875
spec 4823 127 4876
spec 4793 1 4877
mp 4763 4878 1235
mp 4736 4879 1235
subst 4751 127 1 4880 1235
intro 4881
* 6 2243
s 4883
= 184 4884
imp 4885 89
all 4886
imp 4887 89
* 1 4884
+ 4889 17
= 2374 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
imp 4888 4895
imp 4896 89
= 1 485
refl 240
law 4899
subst 4898 240 5 4721 4900
subst 4897 5 240 4901 1235
mp 4736 4882 4902
subst 4720 240 5 4721 4903
mp 4077 1235 4904
intro 4905
mp 4634 4705 4906
intro 4907
dne 4908
intro 4909
intro 4910
gen 4911
gen 4912
mp 4402 4632 4913
intro 4914
intro 4915
mp 4424 1235 1235
intro 4917
intro 4918
mp 4426 1235 4919
intro 4920
dne 4921
mp 4424 4916 4922
intro 4923
mp 4420 1235 1235
intro 4925
intro 4926
mp 4426 1235 4927
intro 4928
dne 4929
mp 4420 4924 4930
intro 4931
mp 4427 4932 1235
mp 4631 1235 4933
intro 4934
gen 4935
mp 4429 4624 4936
intro 4937
dne 4938
mp 4405 1235 4939
intro 4940
gen 4941
mp 4381 4398 4942
intro 4943
dne 4944
mp 4379 1235 4945
intro 4946
gen 4947
mp 4326 4368 4948
intro 4949
dne 4950
intro 4951
= 25 183
imp 4953 89
all 4954
imp 4955 89
imp 201 123
imp 4956 4957
spec 139 208 4566
spec 4958 17 4959
spec 117 1 1235
mp 117 4960 4961
mp 775 4962 1235
mp 683 4952 4963
intro 4964
intro 4965
gen 4966
mp 4350 4367 4967
mp 4329 4337 4968
intro 4969
intro 4970
intro 4971
gen 4972
gen 4973
gen 4974
gen 4975
mp 921 4316 4976
intro 4977
mp 304 1235 1235
intro 4979
intro 4980
mp 306 1235 4981
intro 4982
dne 4983
+ 5 299
= 4985 142
spec 4561 299 1235
* 5 323
+ 17 4988
= 4989 1
= 1 240
refl 142
law 4992
subst 4991 142 300 1235 4993
= 25 42
spec 15 5 1235
spec 4995 299 4996
subst 4990 300 142 4994 4997
mp 4986 4987 4998
intro 4999
mp 4563 1235 5000
intro 5001
gen 5002
mp 303 4984 5003
intro 5004
dne 5005
intro 5006
gen 5007
gen 5008
gen 5009
gen 5010
mp 888 4978 5011
intro 5012
= 7 142
imp 5014 89
all 5015
imp 5016 89
* 6 240
s 5018
* 5019 1
* 4407 17
s 5021
= 5020 5022
imp 5023 89
all 5024
imp 5025 89
imp 5017 5026
all 5027
imp 5028 89
all 5029
imp 219 587
imp 648 5031
all 5032
* 6 485
s 5034
* 5035 1
* 2702 17
s 5037
= 5036 5038
imp 5039 89
all 5040
imp 5041 89
imp 775 5042
all 5043
imp 5044 89
all 5045
imp 5046 89
imp 5033 5047
imp 724 5048
spec 792 17 1235
spec 5049 5 5050
mp 830 5051 1235
mp 833 5052 1235
= 429 4407
imp 5054 89
all 5055
imp 5056 89
+ 4412 127
= 5 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5057 5063
imp 5064 89
imp 954 4077
imp 939 5066
all 5067
all 5068
imp 5069 89
imp 5065 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
* 323 5
s 5076
* 322 240
+ 5078 17
* 5077 5079
+ 240 5080
= 5081 329
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 327 5086
imp 5087 89
* 4438 127
s 5089
* 4437 376
+ 5091 142
* 5090 5092
+ 376 5093
= 5094 852
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 850 5099
imp 5100 89
imp 859 5101
imp 844 5102
all 5103
all 5104
imp 5105 89
imp 5088 5106
imp 5107 89
s 308
* 293 142
+ 5110 5
* 5109 5111
+ 142 5112
spec 5073 5113 1235
= 25 322
imp 5115 89
all 5116
imp 5117 89
imp 136 2988
spec 190 5 1235
spec 5119 293 5120
= 143 322
imp 5122 89
all 5123
imp 5124 89
= 25 142
imp 5126 89
all 5127
imp 5128 89
= 128 240
imp 5130 89
all 5131
imp 5132 89
imp 1913 136
imp 5133 5134
= 143 17
imp 5136 89
all 5137
imp 5138 89
imp 123 892
imp 5139 5140
all 5141
spec 140 5 1235
spec 5142 127 5143
spec 5135 293 5144
mp 5129 5145 1235
+ 2567 1
= 5147 322
imp 5148 89
all 5149
imp 5150 89
= 143 2567
imp 5152 89
all 5153
imp 5154 89
* 51 240
= 1905 5156
imp 5157 89
all 5158
imp 5159 89
+ 5156 1
= 5161 5
imp 5162 89
all 5163
imp 5164 89
imp 5165 1913
imp 5160 5166
= 3852 17
imp 5168 89
all 5169
imp 5170 89
imp 123 3856
imp 5171 5172
all 5173
spec 140 127 1235
spec 5174 2544 5175
spec 5167 293 5176
= 127 2544
imp 4791 1913
spec 125 127 1235
spec 5179 2544 5180
= 1 2567
spec 56 127 1235
refl 2544
law 5184
subst 5182 2544 127 5183 5185
mp 5178 5181 5186
mp 5155 5177 5187
= 143 142
imp 5189 89
all 5190
imp 5191 89
= 356 261
imp 5193 89
all 5194
imp 5195 89
= 356 238
imp 5197 89
all 5198
imp 5199 89
= 5161 246
imp 5201 89
all 5202
imp 5203 89
imp 1913 5204
imp 5200 5205
= 356 241
imp 5207 89
all 5208
imp 5209 89
+ 2582 1
= 5211 557
imp 5212 89
all 5213
imp 5214 89
imp 123 5215
imp 5210 5216
all 5217
= 5211 163
imp 5219 89
all 5220
imp 5221 89
imp 123 5222
imp 830 5223
all 5224
all 5225
spec 172 51 1235
spec 5226 183 5227
spec 5218 127 5228
spec 5206 127 5229
spec 460 17 1235
mp 5196 5230 5231
spec 107 127 1235
mp 5192 5232 5233
mp 5151 5188 5234
mp 5125 5146 5235
mp 5118 5121 5236
mp 327 1235 5237
* 1 5111
+ 5239 142
* 5240 294
+ 5241 5
= 5113 5242
spec 5083 5240 1235
s 807
* 5245 5079
+ 240 5246
* 1 5079
+ 5248 240
* 5249 323
+ 5250 17
= 5247 5251
* 4407 1
s 5253
* 4406 485
+ 5255 5
* 5254 5256
+ 485 5257
* 1 5256
+ 5259 485
* 5260 4407
+ 5261 5
= 5258 5262
all 5263
* 4438 1
s 5265
* 4437 17
+ 5267 5
* 5266 5268
+ 17 5269
* 1 5268
+ 5271 17
* 5272 4438
+ 5273 5
= 5270 5274
all 5275
all 5276
spec 805 293 1235
spec 5277 142 5278
spec 5264 5 5279
spec 5252 1 5280
mp 5243 5244 5281
intro 5282
mp 5085 5238 5283
intro 5284
mp 5088 1235 5285
* 846 1
= 5287 5093
imp 5288 89
all 5289
imp 5290 89
* 3556 1
= 5292 5
imp 5293 89
all 5294
imp 5295 89
+ 491 5
= 5297 3593
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 3592 5302
imp 5303 89
imp 5296 5304
imp 3600 5305
+ 5255 127
* 5022 5307
= 184 3602
imp 5309 89
all 5310
imp 5311 89
+ 3607 17
= 540 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
* 3602 1
= 5321 5
imp 5322 89
all 5323
imp 5324 89
+ 540 5
= 5326 5313
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5312 5331
imp 5332 89
imp 5325 5333
imp 5320 5334
all 5335
= 184 4208
imp 5337 89
all 5338
imp 5339 89
+ 4213 17
= 2243 5341
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
imp 5340 5346
imp 5347 89
* 4208 1
= 5349 5
imp 5350 89
all 5351
imp 5352 89
+ 2243 5
= 5354 5341
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5340 5359
imp 5360 89
imp 5353 5361
imp 5348 5362
all 5363
all 5364
= 2374 329
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 327 5370
imp 5371 89
+ 2374 5
= 5373 329
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 327 5378
imp 5379 89
imp 811 5380
imp 5372 5381
all 5382
all 5383
all 5384
spec 825 485 1235
spec 5385 240 5386
spec 5365 5 5387
spec 5336 1 5388
spec 5306 5308 5389
mp 859 5390 1235
= 5287 5090
imp 5392 89
all 5393
imp 5394 89
* 486 376
s 5396
* 5397 142
s 5398
= 5292 5399
imp 5400 89
all 5401
imp 5402 89
* 5399 5
= 5292 5404
imp 5405 89
all 5406
imp 5407 89
imp 5403 5408
= 5321 17
imp 5410 89
all 5411
imp 5412 89
= 5321 69
imp 5414 89
all 5415
imp 5416 89
imp 5413 5417
all 5418
spec 668 5019 1235
spec 5419 5022 5420
spec 5409 5307 5421
= 7 485
imp 5423 89
all 5424
imp 5425 89
* 6 376
s 5427
* 5428 1
= 5429 5399
imp 5430 89
all 5431
imp 5432 89
imp 5426 5433
spec 5434 5 1235
mp 844 5435 1235
mp 5395 5422 5436
mp 5291 5391 5437
intro 5438
intro 5439
gen 5440
gen 5441
mp 5105 5286 5442
intro 5443
mp 5108 5114 5444
intro 5445
mp 5075 1235 5446
intro 5447
gen 5448
mp 5030 5053 5449
intro 5450
dne 5451
intro 5452
intro 5453
intro 5454
gen 5455
gen 5456
gen 5457
gen 5458
mp 883 5013 5459
intro 5460
mp 327 1235 1235
intro 5462
intro 5463
mp 335 1235 5464
intro 5465
dne 5466
mp 327 1235 5467
mp 333 1235 1235
intro 5469
intro 5470
mp 335 1235 5471
intro 5472
dne 5473
+ 485 17
= 5475 5058
imp 5476 89
all 5477
imp 5478 89
= 5253 17
imp 5480 89
all 5481
+ 376 127
+ 4443 142
= 5483 5484
imp 5485 89
all 5486
imp 5487 89
* 8 4407
+ 5489 127
= 5475 5490
spec 5486 8 1235
* 18 4438
+ 5493 142
= 4123 5494
* 5 4407
+ 5496 127
= 1 376
refl 485
law 5499
subst 5498 485 5497 1235 5500
* 17 4438
+ 5502 142
+ 5503 1
= 5504 5494
= 1 127
* 4438 5
= 1 5507
refl 5253
law 5509
subst 5508 5253 17 1235 5510
refl 17
law 5512
subst 5506 17 5253 5511 5513
+ 5503 5507
= 5515 1
* 142 240
* 1 5517
* 1 240
* 5 5517
* 5 240
+ 5521 127
+ 5520 5522
+ 5 5523
+ 5519 5524
+ 5518 5525
+ 1 5526
= 1 5494
= 5494 1
+ 5520 5521
+ 5 5530
+ 5519 5531
+ 5518 5532
+ 1 5533
+ 5534 127
* 240 485
* 5 5536
* 5 485
* 17 5536
* 17 485
+ 5539 5540
+ 17 5541
+ 5538 5542
+ 5537 5543
+ 5 5544
+ 5545 142
= 5546 1
+ 5533 127
+ 1 5548
+ 5544 142
+ 5 5550
= 5551 8
= 5550 1
+ 5532 127
+ 5518 5554
+ 5543 142
+ 5537 5556
+ 5537 1
= 5557 5558
= 5556 1
+ 5531 127
+ 5519 5561
+ 5542 142
+ 5538 5563
+ 5538 1
= 5564 5565
= 5563 1
+ 5530 127
+ 5 5568
+ 5541 142
+ 17 5570
= 5571 25
+ 5541 1
+ 5540 1
+ 5539 5574
= 5573 5575
* 485 376
* 127 5577
+ 5578 5
+ 5579 1
+ 5578 8
= 5580 5581
all 5582
spec 23 5520 1235
spec 5583 5521 5584
spec 5576 127 5585
refl 5569
law 5587
subst 5572 5568 5523 5586 5588
+ 5542 1
+ 17 5573
= 5590 5591
+ 127 8
= 174 5593
all 5594
spec 23 5 1235
spec 5595 5530 5596
spec 5592 127 5597
subst 5567 5569 5524 5589 5598
refl 5562
law 5600
subst 5566 5561 5524 5599 5601
+ 5543 1
+ 5538 5590
= 5603 5604
* 17 376
+ 5606 5
+ 5607 1
+ 5606 8
= 5608 5609
all 5610
spec 23 5519 1235
spec 5611 5531 5612
spec 5605 127 5613
subst 5560 5562 5525 5602 5614
refl 5555
law 5616
subst 5559 5554 5525 5615 5617
+ 5544 1
+ 5537 5603
= 5619 5620
* 17 5577
+ 5622 5
+ 5623 1
+ 5622 8
= 5624 5625
all 5626
spec 23 5518 1235
spec 5627 5532 5628
spec 5621 127 5629
subst 5553 5555 5526 5618 5630
refl 5549
law 5632
subst 5552 5548 5526 5631 5633
+ 5545 1
+ 5 5619
= 5635 5636
spec 23 1 1235
spec 22 5533 5638
spec 5637 127 5639
subst 5547 5549 5527 5634 5640
+ 1 142
= 5494 5642
= 5493 1
+ 5517 240
+ 51 5645
* 13 5646
+ 5 17
+ 5536 485
+ 51 5649
* 5648 5650
= 5651 1
+ 5518 5519
+ 1 5653
+ 5654 5531
+ 5537 5538
+ 5 5656
+ 5657 5542
= 5658 1
+ 5653 5531
+ 1 5660
+ 5656 5542
+ 5 5662
= 5663 8
+ 5656 1
+ 5537 5565
= 5665 5666
spec 5627 5519 5628
spec 5667 5531 5668
refl 5661
law 5670
subst 5664 5660 5533 5669 5671
+ 5657 1
+ 5 5665
= 5673 5674
spec 22 5653 5638
spec 5675 5531 5676
subst 5659 5661 5534 5672 5677
* 1 5646
* 5 5646
+ 5679 5680
* 5 5650
* 17 5650
+ 5682 5683
= 5684 1
+ 5654 5680
+ 5657 5683
= 5687 5673
= 5683 1
* 5 51
* 5 5645
+ 5690 5691
* 17 51
* 17 5649
+ 5693 5694
= 5695 1
+ 5 5691
+ 17 5694
= 5698 25
+ 5536 1
* 17 5700
+ 5539 70
= 5701 5702
* 127 8
+ 163 657
= 5704 5705
all 5706
spec 74 5 1235
spec 5707 5517 5708
spec 5703 240 5709
refl 5697
law 5711
subst 5699 5691 5530 5710 5712
+ 1 5694
= 5695 5714
spec 53 5 1235
refl 5692
law 5717
subst 5715 5690 5 5716 5718
subst 5696 5697 5531 5713 5719
* 17 356
+ 5693 70
= 5721 5722
spec 5707 51 5708
spec 5723 5645 5724
subst 5689 5692 5531 5720 5725
refl 5686
law 5727
subst 5688 5680 5531 5726 5728
+ 1 5683
= 5684 5730
= 5682 1
* 1 5645
+ 52 5733
* 5 5649
+ 5690 5735
= 5736 1
+ 1 5733
+ 5 5735
= 5739 8
* 5 5700
+ 5537 59
= 5741 5742
spec 74 1 1235
spec 73 5517 5744
spec 5743 240 5745
refl 5738
law 5747
subst 5740 5733 5653 5746 5748
+ 1 5735
= 5736 5750
spec 53 1 1235
refl 5734
law 5753
subst 5751 52 1 5752 5754
subst 5737 5738 5654 5749 5755
* 5 356
+ 5690 59
= 5757 5758
spec 73 51 5744
spec 5759 5645 5760
subst 5732 5734 5654 5756 5761
refl 5681
law 5763
subst 5731 5679 5654 5762 5764
subst 5685 5686 5655 5729 5765
* 5648 1
+ 59 70
= 5767 5768
spec 80 1 1235
spec 79 5 5770
spec 5769 5646 5771
subst 5652 5681 5655 5766 5772
subst 5652 5655 5534 5678 5773
* 13 4407
* 5648 4438
= 5776 5767
= 4438 1
+ 5645 51
+ 5649 51
= 5780 1
+ 51 240
+ 5517 5782
+ 5536 356
+ 51 5700
= 5784 5785
+ 5577 8
+ 5577 1
+ 5 5788
= 5787 5789
all 5790
spec 34 5517 1235
spec 5791 51 5792
spec 5786 240 5793
+ 240 51
+ 5517 5795
+ 485 51
+ 5536 5797
= 5798 5700
+ 1 485
= 3852 5800
spec 15 240 1235
spec 5801 51 5802
refl 5796
law 5804
subst 5799 5795 5782 5803 5805
+ 5649 1
+ 5536 3852
= 5807 5808
+ 5577 5
+ 5810 1
= 5811 5787
all 5812
spec 23 5517 1235
spec 5813 240 5814
spec 5809 51 5815
subst 5781 5796 5783 5806 5816
subst 5781 5783 5646 5794 5817
s 5645
= 1 5780
+ 5645 0
s 5821
+ 5649 0
s 5823
= 5824 208
add0 5645
law 5826
refl 5822
law 5828
subst 5825 5821 5645 5827 5829
addS 5645 0
law 5831
subst 5781 5822 5819 5830 5832
refl 5779
law 5834
subst 5820 5779 5819 5833 5835
= 4438 208
= 4437 1
+ 51 142
* 5839 240
* 5782 485
= 5841 1
+ 240 5517
spec 5801 5517 5802
+ 5156 5517
* 51 485
+ 5846 5536
+ 1 5536
= 5847 5848
spec 56 240 1235
refl 5845
law 5851
subst 5849 5156 240 5850 5852
* 5782 1
* 240 1
+ 55 5855
= 5854 5856
+ 51 5
* 5858 1
+ 55 59
= 5859 5860
all 5861
spec 80 51 1235
spec 5862 142 5863
spec 5857 240 5864
subst 5842 5845 5843 5853 5865
subst 5842 5843 5645 5844 5866
* 1 485
= 4437 5868
= 241 1
+ 142 51
+ 1 240
= 1905 5872
spec 15 142 1235
spec 5873 51 5874
= 1 5795
= 5795 1
+ 142 0
s 5878
+ 240 0
s 5880
= 5881 208
add0 142
law 5883
refl 5879
law 5885
subst 5882 5878 142 5884 5886
addS 142 0
law 5888
subst 5877 5879 238 5887 5889
refl 5871
law 5891
subst 5876 5871 238 5890 5892
subst 5870 5871 5839 5875 5893
refl 4406
law 5895
subst 5869 238 5839 5894 5896
subst 5838 5840 5645 5867 5897
refl 4407
law 5899
subst 5837 4406 5645 5898 5900
subst 5778 5819 5779 5836 5901
subst 5778 5779 5646 5818 5902
refl 5775
law 5904
subst 5777 4407 5646 5903 5905
= 5493 4443
spec 4995 1 4996
refl 5489
law 5909
subst 5907 8 13 5908 5910
subst 5644 5775 5647 5906 5911
subst 5644 5647 5534 5774 5912
refl 5490
law 5914
subst 5643 5489 5534 5913 5915
subst 5529 5535 5527 5641 5916
subst 5528 5490 5527 5917 5915
+ 5524 5654
+ 5540 142
+ 5539 5920
+ 17 5921
+ 5922 5657
= 5923 1
+ 5519 5523
+ 5518 5925
+ 1 5926
+ 5 5927
+ 5538 5921
+ 5537 5929
+ 5 5930
+ 17 5931
= 5932 1
+ 5 5926
+ 1 5934
+ 17 5930
+ 5 5936
= 5937 8
= 5936 1
+ 5 5925
+ 5518 5940
+ 17 5929
+ 5537 5942
= 5943 5558
+ 17 5565
+ 5538 25
= 5945 5946
+ 5 128
= 5593 5948
all 5949
spec 34 5 1235
spec 5950 5519 5951
spec 5947 5523 5952
refl 5941
law 5954
subst 5944 5940 5525 5953 5955
+ 17 5558
+ 5537 25
= 5957 5958
spec 5950 5518 5951
spec 5959 5925 5960
subst 5939 5941 5526 5956 5961
refl 5935
law 5963
subst 5938 5934 5526 5962 5964
spec 5950 1 5951
spec 32 5926 5966
subst 5933 5935 5527 5965 5967
+ 5523 5654
+ 5 5969
+ 5921 5657
+ 17 5971
= 5972 25
= 5971 1
+ 5519 5522
+ 5518 5975
+ 1 5976
+ 5520 5977
+ 5538 5920
+ 5537 5979
+ 5 5980
+ 5539 5981
= 5982 1
+ 5520 5976
+ 1 5984
+ 5539 5980
+ 5 5986
= 5987 8
= 5986 1
+ 5520 5975
+ 5518 5990
+ 5539 5979
+ 5537 5992
= 5993 5558
+ 5539 5565
+ 5539 1
+ 5538 5996
= 5995 5997
+ 5578 1
+ 5 5999
= 5581 6000
all 6001
spec 34 5520 1235
spec 6002 5519 6003
spec 5998 5522 6004
refl 5991
law 6006
subst 5994 5990 5925 6005 6007
+ 5539 5558
+ 5537 5996
= 6009 6010
spec 6002 5518 6003
spec 6011 5975 6012
subst 5989 5991 5926 6008 6013
refl 5985
law 6015
subst 5988 5984 5926 6014 6016
+ 5539 8
+ 5 5996
= 6018 6019
spec 6002 1 6003
spec 6020 5976 6021
subst 5983 5985 5927 6017 6022
+ 5522 5654
+ 5520 6024
+ 5920 5657
+ 5539 6026
= 6027 5996
= 6026 1
+ 5519 127
+ 5518 6030
+ 1 6031
+ 5521 6032
+ 5538 142
+ 5537 6034
+ 5 6035
+ 5540 6036
= 6037 1
+ 5521 6031
+ 1 6039
+ 5540 6035
+ 5 6041
= 6042 8
= 6041 1
+ 5521 6030
+ 5518 6045
+ 5540 6034
+ 5537 6047
= 6048 5558
+ 5540 5565
+ 5538 5574
= 6050 6051
* 127 376
+ 6053 8
+ 6053 1
+ 5 6055
= 6054 6056
all 6057
spec 34 5521 1235
spec 6058 5519 6059
spec 6052 127 6060
refl 6046
law 6062
subst 6049 6045 5975 6061 6063
+ 5540 5558
+ 5537 5574
= 6065 6066
spec 6058 5518 6059
spec 6067 6030 6068
subst 6044 6046 5976 6064 6069
refl 6040
law 6071
subst 6043 6039 5976 6070 6072
+ 5540 8
+ 5 5574
= 6074 6075
spec 6058 1 6059
spec 6076 6031 6077
subst 6038 6040 5977 6073 6078
+ 127 5654
+ 5521 6080
+ 142 5657
+ 5540 6082
= 6083 5574
= 6082 1
+ 127 5653
+ 1 6086
+ 142 5656
+ 5 6088
= 6089 8
= 6088 1
+ 127 5519
+ 5518 6092
+ 142 5538
+ 5537 6094
= 6095 5558
= 143 5642
spec 15 127 1235
spec 6097 5519 6098
refl 6093
law 6100
subst 6096 6092 6030 6099 6101
+ 142 5558
+ 5537 143
= 6103 6104
+ 240 8
+ 5 1905
= 6106 6107
all 6108
spec 34 127 1235
spec 6109 5518 6110
spec 6105 5519 6111
subst 6091 6093 6031 6102 6112
refl 6087
law 6114
subst 6090 6086 6031 6113 6115
+ 142 8
+ 5 143
= 6117 6118
spec 6109 1 6110
spec 6119 5653 6120
subst 6085 6087 6032 6116 6121
refl 6081
law 6123
subst 6084 6080 6032 6122 6124
+ 5920 1
+ 5540 143
= 6126 6127
+ 6053 5
+ 6129 1
= 6130 6054
all 6131
spec 23 5521 1235
spec 6132 127 6133
spec 6128 5654 6134
subst 6029 6081 6033 6125 6135
subst 6029 6033 5977 6079 6136
refl 6025
law 6138
subst 6028 6024 5977 6137 6139
+ 5921 1
+ 5539 6126
= 6141 6142
spec 5583 5522 5584
spec 6143 5654 6144
subst 5974 6025 5978 6140 6145
subst 5974 5978 5927 6023 6146
refl 5970
law 6148
subst 5973 5969 5927 6147 6149
+ 5922 1
+ 17 6141
= 6151 6152
spec 5595 5523 5596
spec 6153 5654 6154
subst 5924 5970 5928 6150 6155
subst 5924 5928 5527 5968 6156
+ 5524 5253
+ 5922 5507
= 6159 6151
= 5507 1
* 5646 1
* 5650 5
= 6163 1
* 5645 1
+ 55 6165
* 5649 5
+ 357 6167
= 6168 1
+ 1 6165
+ 5 6167
= 6171 8
= 6167 1
* 5517 1
+ 6174 5855
* 5536 5
* 485 5
+ 6176 6177
= 6178 1
+ 5518 5855
+ 5537 6177
= 6181 5558
* 485 1
= 6183 5868
spec 66 240 1235
spec 6184 1 6185
refl 6180
law 6187
subst 6182 5855 5519 6186 6188
+ 1 6177
= 6178 6190
= 6176 1
* 142 5519
* 240 5538
= 6194 1
* 1 142
* 6196 240
* 5521 1
* 5 5855
= 6198 6199
spec 86 1 1235
spec 85 142 6201
spec 6200 240 6202
* 142 1
* 6204 240
* 240 5
* 6206 485
= 6207 5868
= 5855 5519
spec 66 142 1235
spec 6209 1 6210
refl 6205
law 6212
subst 6208 6204 6196 6211 6213
= 1 6207
* 6206 1
* 240 59
= 6216 6217
* 6177 1
* 485 59
= 6219 6220
all 6221
spec 86 142 1235
spec 6222 1 6223
spec 6218 240 6224
subst 6215 6205 6193 6225 6213
subst 6195 6205 6197 6214 6226
subst 6195 6197 5518 6203 6227
* 142 5855
* 240 6177
= 6230 5855
refl 6229
law 6232
subst 6231 5855 5519 6186 6233
* 5536 1
* 240 6183
= 6235 6236
spec 6222 240 6223
spec 6237 1 6238
subst 6192 6229 6193 6234 6239
subst 6192 6193 5518 6228 6240
refl 6175
law 6242
subst 6191 6174 5518 6241 6243
subst 6179 6180 5653 6189 6244
* 5649 1
+ 6235 6183
= 6246 6247
* 5810 1
* 5577 1
+ 6250 59
= 6249 6251
all 6252
spec 80 5517 1235
spec 6253 240 6254
spec 6248 1 6255
subst 6173 6175 5653 6245 6256
refl 6170
law 6258
subst 6172 6165 5653 6257 6259
+ 1 6167
= 6168 6261
spec 56 1 1235
refl 6166
law 6264
subst 6262 55 1 6263 6265
subst 6169 6170 5654 6260 6266
* 5650 1
+ 55 6246
= 6268 6269
spec 5862 5645 5863
spec 6270 1 6271
subst 6164 6166 5654 6267 6272
= 5507 64
subst 6274 4407 5646 5903 5510
subst 6161 6162 5654 6273 6275
refl 6158
law 6277
subst 6160 5253 5654 6276 6278
+ 1 5507
= 5515 6280
= 5503 1
= 5503 5642
= 5502 1
= 5502 70
refl 5496
law 6286
subst 6285 4407 5646 5903 6287
subst 6284 5680 5531 5726 6288
refl 5497
law 6290
subst 6283 5496 5531 6289 6291
subst 6282 5561 5524 5599 6292
+ 5497 5253
refl 6294
law 6295
subst 6281 5497 5524 6293 6296
subst 5516 6158 5919 6279 6297
subst 5516 5919 5527 6157 6298
subst 5516 5527 5490 5918 6299
subst 5505 5253 17 5514 6300
subst 5495 5497 485 5501 6301
mp 5491 5492 6302
intro 6303
mp 5488 1235 6304
intro 6305
gen 6306
mp 5482 1235 6307
intro 6308
dne 6309
mp 5479 1235 6310
intro 6311
gen 6312
mp 332 5474 6313
intro 6314
dne 6315
mp 816 5468 6316
intro 6317
intro 6318
intro 6319
gen 6320
gen 6321
gen 6322
gen 6323
gen 6324
mp 826 5461 6325
intro 6326
* 142 127
+ 6328 17
* 922 6329
+ 127 6330
= 6331 1
* 5 127
* 1 6333
* 17 127
* 1 6335
* 127 127
* 17 6337
* 1 6338
+ 17 6335
+ 5 6340
+ 6339 6341
+ 6336 6342
+ 6334 6343
+ 64 6344
* 5 6329
+ 6346 127
* 6347 238
+ 6348 17
= 1 6349
= 6349 1
+ 6339 6340
+ 6336 6352
+ 6334 6353
+ 64 6354
+ 6355 5
* 5 17
* 17 142
* 5 6358
* 127 142
* 5 6360
* 142 142
* 127 6362
* 5 6363
+ 127 6360
+ 6364 6365
+ 6361 6366
+ 6359 6367
+ 6357 6368
+ 6369 17
= 6370 1
+ 6354 5
+ 64 6372
+ 6368 17
+ 6357 6374
+ 6357 1
= 6375 6376
= 6374 1
+ 6353 5
+ 6334 6379
+ 6367 17
+ 6359 6381
+ 6359 1
= 6382 6383
= 6381 1
+ 6352 5
+ 6336 6386
+ 6366 17
+ 6361 6388
+ 6361 1
= 6389 6390
= 6388 1
+ 6340 5
+ 6339 6393
+ 6365 17
+ 6364 6395
+ 6364 1
= 6396 6397
= 6395 1
+ 5 6335
+ 17 6400
+ 127 25
+ 17 128
= 6402 6403
all 6119
spec 34 17 1235
spec 6405 5 6406
spec 6404 6335 6407
+ 6335 5
+ 17 6409
+ 6360 17
+ 127 6411
= 6412 128
+ 6360 1
+ 1 6360
= 6414 6415
spec 15 6335 1235
spec 6416 5 6417
refl 6410
law 6419
subst 6413 6409 6400 6418 6420
+ 6365 1
+ 127 6414
= 6422 6423
+ 3930 1
= 6425 6117
all 6426
spec 23 17 1235
spec 6427 6335 6428
spec 6424 5 6429
subst 6399 6410 6401 6421 6430
subst 6399 6401 6341 6408 6431
refl 6394
law 6433
subst 6398 6393 6341 6432 6434
+ 6366 1
+ 6364 6422
= 6436 6437
* 240 240
* 142 6439
* 17 6440
+ 6441 5
+ 6442 1
+ 6441 8
= 6443 6444
all 6445
spec 23 6339 1235
spec 6446 6340 6447
spec 6438 5 6448
subst 6392 6394 6342 6435 6449
refl 6387
law 6451
subst 6391 6386 6342 6450 6452
+ 6367 1
+ 6361 6436
= 6454 6455
* 17 5517
+ 6457 5
+ 6458 1
+ 6457 8
= 6459 6460
all 6461
spec 23 6336 1235
spec 6462 6352 6463
spec 6456 5 6464
subst 6385 6387 6343 6453 6465
refl 6380
law 6467
subst 6384 6379 6343 6466 6468
+ 6368 1
+ 6359 6454
= 6470 6471
* 127 240
* 17 6473
+ 6474 5
+ 6475 1
+ 6474 8
= 6476 6477
all 6478
spec 23 6334 1235
spec 6479 6353 6480
spec 6472 5 6481
subst 6378 6380 6344 6469 6482
refl 6373
law 6484
subst 6377 6372 6344 6483 6485
+ 6369 1
+ 6357 6470
= 6487 6488
+ 6409 1
+ 6335 8
= 6490 6491
all 6492
spec 23 64 1235
spec 6493 6354 6494
spec 6489 5 6495
subst 6371 6373 6345 6486 6496
= 6349 42
= 6348 1
+ 6336 17
+ 64 6500
+ 51 127
* 6501 6502
+ 6361 127
+ 6357 6504
* 6505 5839
= 6506 1
+ 64 6334
+ 6508 6353
+ 6357 6359
+ 6510 1
+ 6357 6383
= 6511 6512
spec 6493 6334 6494
spec 6513 6353 6514
* 64 6502
* 6500 6502
+ 6516 6517
* 6357 5839
* 6504 5839
+ 6519 6520
= 6521 1
+ 6508 6517
+ 6510 6520
= 6524 6511
= 6520 1
+ 6336 6339
+ 6527 6340
+ 6361 6364
+ 6529 1
+ 6361 6397
= 6530 6531
spec 6462 6339 6463
spec 6532 6340 6533
* 6336 6502
* 17 6502
+ 6535 6536
* 6361 5839
* 127 5839
+ 6538 6539
= 6540 1
+ 6527 6536
+ 6529 6539
= 6543 6530
= 6539 1
+ 5693 6335
* 127 51
+ 6547 6360
= 6548 6415
spec 53 17 1235
refl 6546
law 6551
subst 6549 5693 17 6550 6552
* 127 356
+ 6547 657
= 6554 6555
* 142 8
+ 1920 6204
= 6557 6558
all 6559
spec 74 17 1235
spec 6560 51 6561
spec 6556 127 6562
subst 6545 6546 6340 6553 6563
refl 6542
law 6565
subst 6544 6536 6340 6564 6566
+ 1 6539
= 6540 6568
= 6538 1
* 6336 51
* 6336 127
+ 6571 6572
* 6361 51
* 6361 142
+ 6574 6575
= 6576 1
+ 6336 6572
+ 6361 6575
= 6579 6390
= 6575 1
* 6335 127
* 1 6582
* 6360 142
* 5 6584
= 6585 59
* 6360 1
* 127 6204
= 6587 6588
* 1920 1
* 142 59
= 6590 6591
all 6592
spec 86 17 1235
spec 6593 127 6594
spec 6589 127 6595
refl 6583
law 6597
subst 6586 6582 6338 6596 6598
* 6361 1
* 5 6587
= 6600 6601
spec 85 6335 6201
spec 6602 127 6603
subst 6581 6583 6339 6599 6604
refl 6578
law 6606
subst 6580 6572 6339 6605 6607
+ 1 6575
= 6576 6609
spec 53 6336 1235
refl 6573
law 6612
subst 6610 6571 6336 6611 6613
subst 6577 6578 6527 6608 6614
* 6361 356
+ 6574 6600
= 6616 6617
* 6457 8
* 6457 5
* 6457 1
+ 6620 6621
= 6619 6622
all 6623
spec 74 6336 1235
spec 6624 51 6625
spec 6618 127 6626
subst 6570 6573 6527 6615 6627
refl 6537
law 6629
subst 6569 6535 6527 6628 6630
subst 6541 6542 6528 6567 6631
* 6504 1
+ 6600 657
= 6633 6634
* 6458 1
+ 6621 59
= 6636 6637
all 6638
spec 80 6336 1235
spec 6639 17 6640
spec 6635 6502 6641
subst 6526 6537 6528 6632 6642
subst 6526 6528 6353 6534 6643
refl 6523
law 6645
subst 6525 6517 6353 6644 6646
+ 1 6520
= 6521 6648
= 6519 1
* 64 51
* 64 127
+ 6651 6652
* 6357 51
* 6357 142
+ 6654 6655
= 6656 1
+ 64 6652
+ 6357 6655
= 6659 6376
* 6357 1
* 5 70
= 6661 6662
spec 85 5 6201
spec 6663 127 6664
refl 6658
law 6666
subst 6660 6652 6334 6665 6667
+ 1 6655
= 6656 6669
spec 53 64 1235
refl 6653
law 6672
subst 6670 6651 64 6671 6673
subst 6657 6658 6508 6668 6674
* 6357 356
+ 6654 6661
= 6676 6677
* 6335 8
* 6335 5
* 6335 1
+ 6680 6681
= 6679 6682
all 6683
spec 74 64 1235
spec 6684 51 6685
spec 6678 127 6686
subst 6650 6653 6508 6675 6687
refl 6518
law 6689
subst 6649 6516 6508 6688 6690
subst 6522 6523 6509 6647 6691
* 6505 1
+ 6661 6633
= 6693 6694
* 6409 1
+ 6681 59
= 6696 6697
all 6698
spec 80 64 1235
spec 6699 6500 6700
spec 6695 6502 6701
subst 6507 6518 6509 6692 6702
subst 6507 6509 6355 6515 6703
* 6501 261
* 6505 238
= 6706 6693
= 238 1
+ 127 51
spec 6097 51 6098
= 1 5871
= 5871 1
+ 127 0
s 6713
= 5879 208
add0 127
law 6716
refl 6714
law 6718
subst 6715 6713 127 6717 6719
addS 127 0
law 6721
subst 6712 6714 261 6720 6722
refl 6709
law 6724
subst 6711 6709 261 6723 6725
subst 6708 6709 6502 6710 6726
refl 6705
law 6728
subst 6707 261 6502 6727 6729
* 1 238
= 6348 6731
= 6347 1
+ 64 6336
+ 6734 17
+ 6357 6361
+ 6736 1
+ 6357 6390
= 6737 6738
spec 6493 6336 6494
spec 6739 17 6740
= 6347 4123
= 6346 1
* 1 6400
* 5 25
+ 6357 59
= 6745 6746
spec 73 5 5744
spec 6747 6335 6748
= 6346 59
= 6329 1
= 6329 42
= 6204 6196
spec 66 127 1235
spec 6753 17 6754
refl 795
law 6756
subst 6752 713 6335 6755 6757
subst 6751 6409 6400 6418 6758
refl 798
law 6760
subst 6750 795 6400 6759 6761
subst 6743 6744 6734 6749 6762
refl 799
law 6764
subst 6742 798 6734 6763 6765
subst 6733 6735 6501 6741 6766
refl 800
law 6768
subst 6732 799 6501 6767 6769
subst 6499 6705 6503 6730 6770
subst 6499 6503 6355 6704 6771
refl 801
law 6773
subst 6498 800 6355 6772 6774
subst 6351 6356 6345 6497 6775
subst 6350 801 6345 6776 6774
+ 6339 6400
+ 6336 6778
+ 6334 6779
+ 64 6780
+ 17 6781
+ 17 6360
+ 6364 6783
+ 6361 6784
+ 6359 6785
+ 6357 6786
+ 127 6787
= 6788 1
+ 17 6780
+ 64 6790
+ 127 6786
+ 6357 6792
= 6793 6376
= 6792 1
+ 17 6779
+ 6334 6796
+ 127 6785
+ 6359 6798
= 6799 6383
= 6798 1
+ 17 6778
+ 6336 6802
+ 127 6784
+ 6361 6804
= 6805 6390
= 6804 1
+ 6339 6401
+ 127 6783
+ 6364 6809
= 6810 6397
refl 6808
law 6812
subst 6811 6401 6341 6408 6813
+ 127 6397
+ 6364 128
= 6815 6816
spec 6405 6339 6406
spec 6817 6400 6818
subst 6807 6808 6342 6814 6819
refl 6803
law 6821
subst 6806 6802 6342 6820 6822
+ 127 6390
+ 6361 128
= 6824 6825
spec 6405 6336 6406
spec 6826 6778 6827
subst 6801 6803 6343 6823 6828
refl 6797
law 6830
subst 6800 6796 6343 6829 6831
+ 127 6383
+ 6359 128
= 6833 6834
spec 6405 6334 6406
spec 6835 6779 6836
subst 6795 6797 6344 6832 6837
refl 6791
law 6839
subst 6794 6790 6344 6838 6840
+ 127 6376
+ 6357 128
= 6842 6843
spec 6405 64 6406
spec 6844 6780 6845
subst 6789 6791 6345 6841 6846
= 6331 128
= 6330 1
* 1 127
+ 1 6850
+ 51 6851
* 6852 6400
* 5 142
+ 5 6854
+ 51 6855
* 6856 6783
= 6857 1
+ 6334 6527
+ 64 6859
+ 6400 6860
+ 6359 6529
+ 6357 6862
+ 6783 6863
= 6864 1
+ 6339 6335
+ 6336 6866
+ 6334 6867
+ 64 6868
+ 5 6869
+ 6364 6360
+ 6361 6871
+ 6359 6872
+ 6357 6873
+ 17 6874
= 6875 1
+ 5 6868
+ 64 6877
+ 17 6873
+ 6357 6879
= 6880 6376
= 6879 1
+ 5 6867
+ 6334 6883
+ 17 6872
+ 6359 6885
= 6886 6383
= 6885 1
+ 5 6866
+ 6336 6889
+ 17 6871
+ 6361 6891
= 6892 6390
+ 17 6397
+ 6364 25
= 6894 6895
spec 5950 6339 5951
spec 6896 6335 6897
refl 6890
law 6899
subst 6893 6889 6778 6898 6900
+ 17 6390
+ 6361 25
= 6902 6903
spec 5950 6336 5951
spec 6904 6866 6905
subst 6888 6890 6779 6901 6906
refl 6884
law 6908
subst 6887 6883 6779 6907 6909
+ 17 6383
+ 6359 25
= 6911 6912
spec 5950 6334 5951
spec 6913 6867 6914
subst 6882 6884 6780 6910 6915
refl 6878
law 6917
subst 6881 6877 6780 6916 6918
+ 17 6376
+ 6357 25
= 6920 6921
spec 5950 64 5951
spec 6922 6868 6923
subst 6876 6878 6781 6919 6924
+ 6335 6860
+ 5 6926
+ 6360 6863
+ 17 6928
= 6929 25
= 6928 1
+ 6335 6859
+ 64 6932
+ 6360 6862
+ 6357 6934
= 6935 6376
= 6934 1
+ 6335 6527
+ 6334 6938
+ 6360 6529
+ 6359 6940
= 6941 6383
= 6940 1
+ 6335 6339
+ 6336 6944
+ 6360 6364
+ 6361 6946
= 6947 6390
spec 6416 6339 6417
refl 6945
law 6950
subst 6948 6944 6866 6949 6951
+ 6360 6390
+ 6361 6414
= 6953 6954
+ 5517 8
+ 5517 1
+ 5 6957
= 6956 6958
all 6959
spec 34 6335 1235
spec 6960 6336 6961
spec 6955 6339 6962
subst 6943 6945 6867 6952 6963
refl 6939
law 6965
subst 6942 6938 6867 6964 6966
+ 6360 6383
+ 6359 6414
= 6968 6969
spec 6960 6334 6961
spec 6970 6527 6971
subst 6937 6939 6868 6967 6972
refl 6933
law 6974
subst 6936 6932 6868 6973 6975
+ 6360 6376
+ 6357 6414
= 6977 6978
spec 6960 64 6961
spec 6979 6859 6980
subst 6931 6933 6869 6976 6981
refl 6927
law 6983
subst 6930 6926 6869 6982 6984
+ 6783 1
+ 17 6414
= 6986 6987
spec 5595 6335 5596
spec 6988 6860 6989
subst 6865 6927 6870 6985 6990
subst 6865 6870 6781 6925 6991
* 51 6400
* 6851 6400
+ 6993 6994
* 51 6783
* 6855 6783
+ 6996 6997
= 6998 1
+ 6400 6994
+ 6783 6997
= 7001 6986
= 6997 1
+ 6334 6339
+ 6734 7004
+ 6359 6364
+ 6736 7006
= 7007 1
+ 6336 7004
+ 64 7009
+ 6361 7006
+ 6357 7011
= 7012 6376
+ 6361 6383
+ 6359 6390
= 7014 7015
+ 6457 1
+ 5 7017
= 6460 7018
all 7019
spec 34 6336 1235
spec 7020 6334 7021
spec 7016 6339 7022
refl 7010
law 7024
subst 7013 7009 6859 7023 7025
spec 6739 7004 6740
subst 7008 7010 6860 7026 7027
* 6850 6400
+ 6744 7029
* 5 6783
* 6854 6783
+ 7031 7032
= 7033 1
+ 6734 7029
+ 6736 7032
= 7036 6737
= 7032 1
* 6850 5
* 6850 6335
+ 7039 7040
* 6854 17
* 6854 6360
+ 7042 7043
= 7044 1
+ 6334 7040
+ 6359 7043
= 7047 6383
= 7043 1
* 127 6335
* 1 7050
* 142 6360
* 5 7052
= 7053 59
= 7052 1
* 713 127
* 6328 142
= 7057 6196
refl 7056
law 7059
subst 7058 713 6335 6755 7060
= 1 7057
* 6328 1
* 142 657
= 7063 7064
all 6218
spec 86 127 1235
spec 7066 17 7067
spec 7065 127 7068
subst 7062 7056 7050 7069 7060
subst 7055 7056 6582 7061 7070
subst 7055 6582 6338 6596 7071
refl 7051
law 7073
subst 7054 7050 6338 7072 7074
* 6854 1
* 5 6204
= 7076 7077
spec 85 127 6201
spec 7078 6335 7079
subst 7049 7051 6339 7075 7080
refl 7046
law 7082
subst 7048 7040 6339 7081 7083
+ 1 7043
= 7044 7085
= 7042 1
* 1 163
* 5 161
= 7089 59
spec 6753 5 6754
refl 7088
law 7092
subst 7090 163 6333 7091 7093
spec 7078 5 7079
subst 7087 7088 6334 7094 7095
refl 7041
law 7097
subst 7086 7039 6334 7096 7098
subst 7045 7046 7004 7084 7099
* 6854 25
+ 7042 7076
= 7101 7102
* 17 240
* 7104 8
* 7104 5
* 7104 1
+ 7106 7107
= 7105 7108
all 7109
spec 74 6850 1235
spec 7110 5 7111
spec 7103 6335 7112
subst 7038 7041 7004 7100 7113
refl 7035
law 7115
subst 7037 7029 7004 7114 7116
+ 1 7032
= 7033 7118
refl 7030
law 7120
subst 7119 6744 6734 6749 7121
subst 7034 7035 7005 7117 7122
* 6855 1
+ 59 7076
= 7124 7125
spec 79 6850 5770
spec 7126 6400 7127
subst 7003 7030 7005 7123 7128
subst 7003 7005 6860 7028 7129
refl 7000
law 7131
subst 7002 6994 6860 7130 7132
+ 1 6997
= 6998 7134
= 6996 1
* 51 6335
+ 357 7137
* 51 6360
+ 2582 7139
= 7140 1
+ 5 7137
+ 17 7139
= 7143 25
spec 56 6335 1235
refl 7142
law 7146
subst 7144 7137 6335 7145 7147
+ 1 7139
= 7140 7149
spec 56 5 1235
refl 7138
law 7152
subst 7150 357 5 7151 7153
subst 7141 7142 6400 7148 7154
* 51 25
+ 2582 55
= 7156 7157
* 51 8
+ 357 55
= 7159 7160
all 7161
spec 74 51 1235
spec 7162 5 7163
spec 7158 6335 7164
subst 7136 7138 6400 7155 7165
refl 6995
law 7167
subst 7135 6993 6400 7166 7168
subst 6999 7000 6861 7133 7169
* 6856 1
+ 55 7124
= 7171 7172
spec 5862 6851 5863
spec 7173 6400 7174
subst 6858 6995 6861 7170 7175
subst 6858 6861 6781 6992 7176
* 6852 795
* 6856 6329
= 7179 7171
refl 7178
law 7181
subst 7180 795 6400 6759 7182
* 1 6329
= 6330 7184
= 922 1
+ 6851 51
+ 6855 51
= 7188 1
+ 51 6850
+ 1 7190
+ 5 356
+ 51 8
= 7192 7193
spec 34 1 1235
spec 33 51 7195
spec 7194 6850 7196
+ 6850 51
+ 1 7198
+ 6854 51
+ 5 7200
= 7201 8
+ 6854 1
+ 1 6854
= 7203 7204
spec 15 6850 1235
spec 7205 51 7206
refl 7199
law 7208
subst 7202 7198 7190 7207 7209
+ 6855 1
+ 5 7203
= 7211 7212
spec 22 6850 5638
spec 7213 51 7214
subst 7189 7199 7191 7210 7215
subst 7189 7191 6852 7197 7216
s 6851
= 1 7188
+ 6851 0
s 7220
+ 6855 0
s 7222
= 7223 208
add0 6851
law 7225
refl 7221
law 7227
subst 7224 7220 6851 7226 7228
addS 6851 0
law 7230
subst 7189 7221 7218 7229 7231
refl 7187
law 7233
subst 7219 7187 7218 7232 7234
= 922 208
= 246 1
* 6502 1
* 5839 5
= 7239 1
+ 55 657
+ 357 1920
= 7242 1
+ 1 657
+ 5 1920
= 7245 8
spec 6753 1 6754
refl 7244
law 7248
subst 7246 657 6850 7247 7249
+ 1 1920
= 7242 7251
refl 7241
law 7253
subst 7252 55 1 6263 7254
subst 7243 7244 6851 7250 7255
* 5839 1
+ 55 6204
= 7257 7258
spec 5862 127 5863
spec 7259 1 7260
subst 7240 7241 6851 7256 7261
= 246 64
refl 266
law 7264
subst 7263 261 6502 6727 7265
subst 7237 7238 6851 7262 7266
refl 794
law 7268
subst 7236 266 6851 7267 7269
subst 7186 7218 7187 7235 7270
subst 7186 7187 6852 7217 7271
refl 796
law 7273
subst 7185 794 6852 7272 7274
subst 6849 7178 6853 7183 7275
subst 6849 6853 6781 7177 7276
refl 797
law 7278
subst 6848 796 6781 7277 7279
subst 6332 6782 6345 6847 7280
subst 6332 6345 801 6777 7281
gen 7282
gen 7283
gen 7284
gen 7285
mp 806 6327 7286
intro 7287
imp 775 5026
all 7289
imp 7290 89
all 7291
imp 7292 89
imp 219 7293
all 7294
spec 7294 1 1235
spec 107 1 1235
mp 107 7296 7297
intro 7298
imp 278 5026
all 7300
imp 7301 89
all 7302
imp 7303 89
imp 234 7304
imp 7294 7305
all 7306
= 7 0
imp 7308 89
all 7309
imp 7310 89
imp 7311 784
all 7312
imp 7313 89
all 7314
imp 7315 89
imp 112 7316
ind 7294
* 6 127
s 7319
* 7320 1
* 294 0
s 7322
= 7321 7323
imp 7324 89
all 7325
imp 7326 89
imp 7311 7327
all 7328
spec 7314 0 1235
spec 196 1 1235
imp 112 201
imp 375 7332
= 429 17
imp 7334 89
all 7335
imp 7336 89
imp 123 2163
imp 7337 7338
all 7339
spec 140 208 1235
spec 7340 0 7341
spec 7333 1 7342
mp 7311 7343 1235
mp 112 7344 1934
mp 195 7331 7345
intro 7346
dne 7347
intro 7348
gen 7349
mp 7329 7330 7350
intro 7351
intro 7352
mp 7317 7318 7353
spec 4958 5 4959
mp 117 7355 4961
mp 234 7356 1235
mp 219 1235 7357
= 7 238
imp 7359 89
all 7360
imp 7361 89
* 4438 17
s 7363
= 5036 7364
imp 7365 89
all 7366
imp 7367 89
imp 7362 7368
all 7369
imp 7370 89
all 7371
imp 7372 89
* 740 5
= 7374 5254
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
= 128 127
imp 7381 89
all 7382
imp 7383 89
* 846 5
= 7385 5266
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 5017 7392
imp 5192 7393
imp 4436 7394
imp 4433 7395
imp 4015 380
imp 648 7397
all 7398
* 941 5
s 5292
= 7400 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 234 7408
imp 4563 7409
imp 7399 7410
imp 4482 7411
all 7412
= 356 376
imp 7414 89
all 7415
imp 7416 89
imp 728 495
imp 648 7418
all 7419
* 973 5
* 3701 1
s 7422
= 7421 7423
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
all 7428
imp 7429 89
imp 234 7430
imp 735 7431
imp 7420 7432
imp 7417 7433
all 7434
all 7435
spec 756 127 1235
spec 7436 17 7437
spec 7413 17 7438
spec 7396 5 7439
mp 724 7440 1235
mp 731 7441 1235
spec 107 17 1235
mp 7384 7442 7443
mp 994 7444 1235
= 7 241
imp 7446 89
all 7447
imp 7448 89
* 5397 17
s 7450
= 5429 7451
imp 7452 89
all 7453
imp 7454 89
imp 7449 7455
all 7456
imp 7457 89
all 7458
imp 7459 89
= 7 486
imp 7461 89
all 7462
imp 7463 89
* 4707 1
* 4738 17
s 7466
= 7465 7467
imp 7468 89
all 7469
imp 7470 89
imp 7464 7471
all 7472
imp 7473 89
all 7474
imp 7475 89
* 142 7451
+ 7477 17
* 5397 7478
s 7479
= 5429 7480
imp 7481 89
all 7482
imp 7483 89
imp 7449 7484
all 7485
* 17 5254
+ 7487 1
spec 7474 7488 1235
* 973 1
= 7490 5
imp 7491 89
all 7492
imp 7493 89
s 5507
* 5090 7495
* 127 7495
+ 7497 5
* 4438 7498
s 7499
= 1 7480
* 5397 1
s 7502
* 142 7503
+ 7504 1
* 5397 7505
s 7506
* 5399 7503
= 7507 7508
* 4738 1
s 7510
* 5 7511
+ 7512 1
* 4738 7513
s 7514
* 4738 5
s 7516
* 7517 7511
= 7515 7518
all 7519
spec 767 4438 1235
spec 7520 127 7521
spec 7509 5 7522
refl 7500
law 7524
subst 7501 7500 7496 7523 7525
= 1 142
imp 7527 89
* 5399 7451
= 5429 7529
imp 7530 89
all 7531
imp 7532 89
* 4738 240
s 7534
= 7490 7535
imp 7536 89
all 7537
imp 7538 89
* 7535 5
= 7490 7540
imp 7541 89
all 7542
imp 7543 89
imp 7539 7544
= 5349 17
imp 7546 89
all 7547
imp 7548 89
= 5349 69
imp 7550 89
all 7551
imp 7552 89
imp 7549 7553
all 7554
* 208 485
s 7556
spec 668 7557 1235
spec 7555 5090 7558
spec 7545 7495 7559
= 7 240
imp 7561 89
all 7562
imp 7563 89
= 7465 7535
imp 7565 89
all 7566
imp 7567 89
imp 5426 7568
spec 7569 1 1235
spec 225 1 1235
spec 224 142 7571
spec 671 1 1235
spec 670 142 7573
mp 7449 7574 1235
mp 3848 7572 7575
mp 7528 7576 1235
mp 7564 7570 7577
mp 5433 7560 7578
mp 7533 1235 7579
intro 7580
* 4738 127
s 7582
* 7535 7583
= 7465 7584
imp 7585 89
all 7586
imp 7587 89
subst 1826 1 142 1235 1842
* 486 491
s 7590
* 7591 1
= 7592 5
imp 7593 89
all 7594
imp 7595 89
* 7495 5090
= 1 7529
* 5399 1
* 1 5399
= 7599 7600
spec 66 5090 1235
spec 7601 7495 7602
refl 7496
law 7604
subst 7598 7496 7597 7603 7605
* 3671 1
= 7607 7451
imp 7608 89
all 7609
imp 7610 89
= 7592 7583
imp 7612 89
all 7613
imp 7614 89
* 7583 5
= 7592 7616
imp 7617 89
all 7618
imp 7619 89
imp 7615 7620
* 2202 540
s 7622
* 7623 1
= 7624 17
imp 7625 89
all 7626
imp 7627 89
= 7624 69
imp 7629 89
all 7630
imp 7631 89
imp 7628 7632
all 7633
spec 668 3642 1235
spec 7634 7495 7635
spec 7621 5090 7636
* 3642 17
= 7638 7495
spec 7609 17 1235
mp 7639 7640 1235
intro 7641
mp 7611 7637 7642
subst 7596 7597 7496 7606 7643
subst 7588 142 1 7589 7644
mp 7533 1235 7645
intro 7646
mp 7528 7581 7647
intro 7648
dne 7649
subst 7494 7496 7500 7526 7650
intro 7651
gen 7652
mp 7486 7489 7653
intro 7654
mp 7476 1235 7655
intro 7656
gen 7657
mp 7377 1235 7658
intro 7659
dne 7660
mp 7460 1235 7661
intro 7662
gen 7663
mp 7380 7445 7664
intro 7665
dne 7666
mp 7373 1235 7667
intro 7668
gen 7669
mp 7292 7358 7670
intro 7671
dne 7672
intro 7673
intro 7674
gen 7675
mp 7307 7354 7676
mp 7295 7299 7677
intro 7678
intro 7679
gen 7680
gen 7681
mp 793 7288 7682
intro 7683
s 163
* 17 7685
+ 7686 5
* 127 7687
s 7688
= 7689 1
* 17 17
* 5 7691
* 1 7692
* 1 17
+ 7694 6357
+ 7693 7695
+ 51 7696
s 713
* 7698 7685
= 1 7699
= 7699 1
+ 51 6357
+ 51 7694
* 7702 7703
+ 51 6335
+ 51 6333
* 7705 7706
= 7707 1
+ 7693 6357
+ 7703 7709
* 5 6338
+ 7711 6335
+ 7706 7712
= 7713 1
+ 7694 7709
+ 51 7715
+ 6333 7712
+ 51 7717
= 7718 356
+ 7711 1
+ 6333 7720
+ 6333 1
+ 7711 7722
= 7721 7723
+ 6358 8
+ 6358 1
+ 5 7726
= 7725 7727
all 7728
spec 34 7694 1235
spec 7729 7693 7730
spec 7724 6357 7731
refl 7716
law 7733
subst 7719 7715 7696 7732 7734
+ 7706 1
+ 51 7722
= 7736 7737
+ 5858 1
= 7739 7193
all 7740
spec 23 51 1235
spec 7741 7694 7742
spec 7738 7709 7743
subst 7714 7716 7697 7735 7744
* 51 7703
* 6357 7703
+ 7746 7747
* 51 7706
* 6335 7706
+ 7749 7750
= 7751 1
+ 7703 7747
+ 7706 7750
= 7754 7736
= 7750 1
+ 6357 7693
+ 6335 1
+ 1 6335
= 7758 7759
spec 15 6357 1235
spec 7760 7693 7761
* 6357 7694
+ 6654 7763
* 6335 51
* 6335 6333
+ 7765 7766
= 7767 1
+ 6357 7763
+ 6335 7766
= 7770 7758
= 7766 1
* 1 7691
* 5 7773
* 5 6337
* 17 7775
= 7776 1
* 64 7691
spec 6663 7691 6664
* 59 7691
* 69 6337
* 1 6337
= 7781 7782
= 70 7694
spec 66 5 1235
spec 7784 1 7785
refl 7780
law 7787
subst 7783 59 64 7786 7788
= 1 7781
* 163 1
* 127 59
= 7791 7792
all 7793
spec 86 5 1235
spec 7794 1 7795
spec 84 7691 7796
subst 7790 7780 7774 7797 7788
subst 7777 7780 7778 7789 7798
subst 7777 7778 7693 7779 7799
* 17 7694
* 5 7801
* 127 6333
* 17 7803
= 7804 70
= 7803 1
* 7694 17
* 6333 1
* 5 657
= 7808 7809
spec 85 17 6201
spec 7810 17 7811
* 70 17
* 163 127
= 7814 6850
= 657 6850
spec 66 17 1235
spec 7816 1 7817
refl 7813
law 7819
subst 7815 70 7694 7818 7820
= 1 7814
spec 6593 1 6594
spec 7793 17 7823
subst 7822 7813 7801 7824 7820
subst 7806 7813 7807 7821 7825
subst 7806 7807 7773 7812 7826
refl 7802
law 7828
subst 7805 7801 7773 7827 7829
* 17 657
= 6681 7831
spec 7794 17 7795
spec 7832 7694 7833
subst 7772 7802 7774 7830 7834
subst 7772 7774 7693 7800 7835
refl 7769
law 7837
subst 7771 7763 7693 7836 7838
+ 1 7766
= 7767 7840
spec 53 6357 1235
refl 7764
law 7843
subst 7841 6654 6357 7842 7844
subst 7768 7769 7757 7839 7845
* 6335 356
+ 7765 6681
= 7847 7848
* 6360 8
* 6360 5
+ 7851 6587
= 7850 7852
all 7853
spec 74 6357 1235
spec 7854 51 7855
spec 7849 7694 7856
subst 7756 7764 7757 7846 7857
subst 7756 7757 7709 7762 7858
refl 7753
law 7860
subst 7755 7747 7709 7859 7861
+ 1 7750
= 7751 7863
= 7749 1
* 51 51
* 51 7694
+ 7866 7867
* 51 6333
+ 7866 7869
= 7870 1
+ 51 7867
+ 51 7869
= 7873 356
spec 56 7694 1235
refl 7872
law 7876
subst 7874 7867 7694 7875 7877
+ 1 7869
= 7870 7879
spec 56 51 1235
refl 7868
law 7882
subst 7880 7866 51 7881 7883
subst 7871 7872 7703 7878 7884
* 51 356
+ 7866 55
= 7886 7887
spec 7162 51 7163
spec 7888 7694 7889
subst 7865 7868 7703 7885 7890
refl 7748
law 7892
subst 7864 7746 7703 7891 7893
subst 7752 7753 7710 7862 7894
* 7705 1
+ 55 6681
= 7896 7897
spec 5862 6357 5863
spec 7898 7703 7899
subst 7708 7748 7710 7895 7900
subst 7708 7710 7697 7745 7901
* 7702 758
* 7705 7685
= 7904 7896
= 7685 1
+ 7694 51
+ 1 6333
= 7722 7908
spec 15 7694 1235
spec 7909 51 7910
s 7694
+ 6333 51
= 1 7913
= 7913 1
+ 7694 0
s 7916
+ 6333 0
s 7918
= 7919 208
add0 7694
law 7921
refl 7917
law 7923
subst 7920 7916 7694 7922 7924
addS 7694 0
law 7926
subst 7915 7917 7912 7925 7927
refl 7907
law 7929
subst 7914 7907 7912 7928 7930
= 7685 208
refl 758
law 7933
subst 7932 70 7694 7818 7934
subst 7906 7912 7907 7931 7935
subst 7906 7907 7703 7911 7936
refl 7903
law 7938
subst 7905 758 7703 7937 7939
* 1 7685
= 7699 7941
= 7698 1
+ 6357 51
spec 7760 51 7761
s 6357
+ 6335 51
= 1 7947
= 7947 1
+ 6357 0
s 7950
+ 6335 0
s 7952
= 7953 208
add0 6357
law 7955
refl 7951
law 7957
subst 7954 7950 6357 7956 7958
addS 6357 0
law 7960
subst 7949 7951 7946 7959 7961
refl 7944
law 7963
subst 7948 7944 7946 7962 7964
= 7698 208
spec 7816 5 7817
refl 763
law 7968
subst 7966 69 6357 7967 7969
subst 7943 7946 7944 7965 7970
subst 7943 7944 7702 7945 7971
refl 764
law 7973
subst 7942 763 7702 7972 7974
subst 7701 7903 7704 7940 7975
subst 7701 7704 7697 7902 7976
subst 7700 764 7697 7977 7974
+ 7696 51
+ 6333 6335
+ 7711 7980
+ 7981 51
= 7982 1
+ 51 7695
+ 7693 7984
+ 7711 356
+ 51 7720
= 7986 7987
* 17 6363
+ 7989 8
+ 7989 1
+ 5 7991
= 7990 7992
all 7993
spec 34 7693 1235
spec 7994 51 7995
spec 7988 7695 7996
+ 7695 51
+ 7693 7998
+ 7980 51
+ 7711 8000
= 8001 7720
= 8000 1
+ 7694 7702
+ 6333 356
= 8005 7737
spec 7729 51 7730
spec 8006 6357 8007
+ 7694 7944
+ 6333 7947
= 8010 7722
refl 8009
law 8012
subst 8011 7944 7702 7945 8013
+ 7980 1
+ 6333 7758
= 8015 8016
+ 6358 5
+ 8018 1
= 8019 7725
all 8020
spec 23 7694 1235
spec 8021 6357 8022
spec 8017 51 8023
subst 8003 8009 8004 8014 8024
subst 8003 8004 7984 8008 8025
refl 7999
law 8027
subst 8002 7998 7984 8026 8028
+ 7981 1
+ 7711 8015
= 8030 8031
+ 7989 5
+ 8033 1
= 8034 7990
all 8035
spec 23 7693 1235
spec 8036 7695 8037
spec 8032 51 8038
subst 7983 7999 7985 8029 8039
subst 7983 7985 7697 7997 8040
s 7696
= 1 7982
+ 7696 0
s 8044
+ 7981 0
s 8046
= 8047 208
add0 7696
law 8049
refl 8045
law 8051
subst 8048 8044 7696 8050 8052
addS 7696 0
law 8054
subst 7983 8045 8042 8053 8055
refl 7979
law 8057
subst 8043 7979 8042 8056 8058
= 7689 208
= 7688 1
* 1 6357
+ 8062 5
+ 1 8063
* 17 8064
* 5 6335
+ 8066 17
+ 5 8067
* 127 8068
= 8069 1
* 17 8063
+ 70 8071
* 127 8067
+ 163 8073
= 8074 1
+ 7694 8071
+ 6333 8073
= 8077 7722
= 8073 1
* 17 8062
+ 8080 69
* 127 8066
+ 8082 713
= 8083 1
+ 7693 69
+ 7711 713
= 8086 7720
refl 8085
law 8088
subst 8087 69 6357 7967 8089
+ 1 713
= 8083 8091
= 8082 1
* 17 6357
* 1 8094
* 5 7050
= 8096 59
= 7050 1
* 6357 17
spec 7832 17 7833
* 69 17
= 7056 6850
refl 8101
law 8103
subst 8102 69 6357 7967 8104
= 1 7056
* 713 1
* 127 70
= 8107 8108
spec 6593 5 6594
spec 8109 17 8110
subst 8106 8101 8094 8111 8104
subst 8098 8101 8099 8105 8112
subst 8098 8099 7692 8100 8113
refl 8095
law 8115
subst 8097 8094 7692 8114 8116
* 7694 6357
spec 7810 6357 7811
* 70 6357
* 163 6335
= 8121 6336
refl 8120
law 8123
subst 8122 70 7694 7818 8124
= 1 8121
spec 7793 6357 7823
subst 8126 8120 8080 8127 8124
subst 8093 8120 8118 8125 8128
subst 8093 8118 8095 8119 8129
subst 8093 8095 7693 8117 8130
refl 8081
law 8132
subst 8092 8080 7693 8131 8133
subst 8084 8085 7709 8090 8134
+ 8066 1
* 127 8136
+ 8082 657
= 8137 8138
spec 6560 8062 6561
spec 8139 5 8140
subst 8079 8081 7709 8135 8141
refl 8076
law 8143
subst 8078 8071 7709 8142 8144
+ 1 8073
= 8074 8146
refl 8072
law 8148
subst 8147 70 7694 7818 8149
subst 8075 8076 7715 8145 8150
spec 6560 1 6561
spec 5706 8063 8152
subst 8070 8072 7715 8151 8153
subst 8070 7715 7696 7732 8154
= 7688 657
= 7687 1
+ 8063 1
+ 8067 5
= 8159 1
+ 8062 13
+ 8066 8
+ 5 8136
= 8162 8163
* 17 6360
+ 8165 8
+ 8165 1
+ 5 8167
= 8166 8168
all 8169
spec 34 8062 1235
spec 8170 1 8171
spec 8164 5 8172
+ 8062 8
+ 8066 18
= 8175 8136
refl 8174
law 8177
subst 8176 8 13 5908 8178
+ 8067 1
+ 8066 25
= 8180 8181
+ 8165 5
+ 8183 1
= 8184 8166
all 8185
spec 23 8062 1235
spec 8186 5 8187
spec 8182 1 8188
subst 8160 8174 8161 8179 8189
subst 8160 8161 8064 8173 8190
= 7687 13
= 7686 1
* 5 7703
* 17 7706
= 8195 1
+ 5 8062
spec 4995 8062 4996
* 5 7694
+ 5690 8199
* 17 6333
+ 5693 8201
= 8202 1
+ 5 8199
+ 17 8201
= 8205 25
= 8201 1
* 64 17
spec 6663 17 6664
* 59 17
* 69 127
= 8211 6850
refl 8210
law 8213
subst 8212 59 64 7786 8214
= 1 8211
spec 84 17 7796
subst 8216 8210 8199 8217 8214
subst 8207 8210 8208 8215 8218
subst 8207 8208 8062 8209 8219
refl 8204
law 8221
subst 8206 8199 8062 8220 8222
+ 1 8201
= 8202 8224
refl 8200
law 8226
subst 8225 5690 5 5716 8227
subst 8203 8204 8197 8223 8228
spec 5723 7694 5724
subst 8196 8200 8197 8229 8230
subst 8196 8197 8063 8198 8231
= 7686 70
refl 759
law 8234
subst 8233 758 7703 7937 8235
subst 8193 8194 8063 8232 8236
refl 760
law 8238
subst 8192 759 8063 8237 8239
subst 8157 8158 8064 8191 8240
refl 761
law 8242
subst 8156 760 8064 8241 8243
subst 8061 8065 7696 8155 8244
refl 762
law 8246
subst 8060 761 7696 8245 8247
subst 7690 8042 7979 8059 8248
subst 7690 7979 7697 8041 8249
subst 7690 7697 764 7978 8250
gen 8251
gen 8252
gen 8253
mp 768 7684 8254
intro 8255
* 2702 5
* 3642 1
s 8258
= 8257 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
= 58 240
imp 8267 89
all 8268
spec 4435 208 1235
spec 460 1 1235
mp 460 8270 8271
= 128 142
imp 8273 89
all 8274
imp 8275 89
imp 892 201
imp 4320 8277
spec 7340 17 7341
spec 8278 127 8279
+ 208 5
= 8281 17
spec 773 5 1235
+ 6 17
= 8284 1
+ 51 13
+ 183 5
= 1 8287
= 8287 1
+ 51 17
+ 8290 5
= 8291 1
+ 51 18
= 8293 356
refl 7193
law 8295
subst 8294 8 13 5908 8296
+ 8290 1
+ 51 25
= 8298 8299
spec 7741 5 7742
spec 8300 1 8301
subst 8292 7193 8286 8297 8302
= 8287 13
= 183 1
+ 5 51
spec 4995 51 4996
+ 17 51
= 1 8308
= 8308 1
+ 5 0
s 8311
+ 17 0
s 8313
= 8314 208
add0 5
law 8316
refl 8312
law 8318
subst 8315 8311 5 8317 8319
addS 5 0
law 8321
subst 8310 8312 6 8320 8322
refl 8306
law 8324
subst 8309 8306 6 8323 8325
subst 8305 8306 5858 8307 8326
refl 7
law 8328
subst 8304 6 5858 8327 8329
subst 8289 7739 8286 8303 8330
subst 8288 7 8286 8331 8329
+ 356 5
spec 7741 1 7742
spec 7740 5 8334
= 8284 42
= 6 1
+ 1 51
spec 15 1 1235
spec 14 51 8339
= 1 8306
= 8306 1
s 2127
= 8312 208
add0 1
law 8345
refl 8343
law 8347
subst 8344 2127 1 8346 8348
addS 1 0
law 8350
subst 8342 8343 208 8349 8351
refl 8338
law 8353
subst 8341 8338 208 8352 8354
subst 8337 8338 356 8340 8355
refl 8281
law 8357
subst 8336 208 356 8356 8358
subst 8285 8333 8286 8335 8359
subst 8285 8286 7 8332 8360
subst 8285 7 17 1235 8361
mp 8282 8283 8362
intro 8363
mp 775 8280 8364
mp 8276 8365 1235
mp 5017 8272 8366
* 4585 5
s 7607
= 8368 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
* 2702 1
* 2701 2701
* 2701 8378
s 8379
= 8377 8380
imp 8381 89
all 8382
= 356 2701
imp 8384 89
all 8385
imp 8386 89
spec 711 736 1235
= 356 246
imp 8389 89
all 8390
imp 8391 89
imp 648 8392
imp 5200 8393
spec 655 183 1235
spec 8394 240 8395
mp 5196 8396 5231
mp 4482 8397 1235
mp 8387 8388 8398
* 241 491
s 8400
* 8401 5
s 7592
= 8402 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
* 238 17
* 238 4584
* 8411 8412
+ 8413 5
* 4585 8414
= 8415 8369
imp 8416 89
all 8417
imp 8418 89
* 261 2701
* 1240 8420
+ 8421 1
spec 8408 8422 1235
* 2702 8422
* 3642 8421
s 8425
= 8424 8426
spec 8417 8421 1235
= 8415 1
* 2702 8421
+ 8430 8377
* 4585 8413
+ 8432 8368
= 8433 1
+ 8430 8380
* 4584 4584
* 4584 8436
s 8437
+ 8432 8438
= 8439 1
* 845 8421
s 8441
+ 8430 8442
* 3555 8413
s 8444
+ 8432 8445
= 8446 1
+ 2702 845
* 8448 8421
s 8449
+ 4585 3555
* 8451 8413
s 8452
* 1 8413
s 8454
= 8453 8455
= 1 3671
= 3671 1
+ 261 183
* 8459 485
s 8460
+ 238 261
* 8462 376
s 8463
= 8464 1
+ 2701 845
s 8466
= 1 8451
+ 4585 1
+ 4584 1
s 8470
= 8469 8471
spec 11 2701 1235
spec 8472 845 8473
refl 8448
law 8475
subst 8468 8448 8467 8474 8476
= 8464 208
* 8462 1
+ 249 266
= 8479 8480
+ 241 5
* 8482 1
* 241 1
+ 8484 59
= 8483 8485
all 8486
spec 80 261 1235
spec 8487 183 8488
spec 8481 485 8489
refl 8461
law 8491
subst 8478 8460 8466 8490 8492
subst 8465 8467 8448 8477 8493
* 1 376
s 8495
= 3671 8496
+ 261 17
s 8498
= 1 8462
addS 261 17
law 8501
refl 8459
law 8503
subst 8500 8459 8499 8502 8504
= 241 208
+ 238 127
= 1 8507
refl 8498
law 8509
subst 8508 8498 142 1235 8510
refl 238
law 8512
subst 8506 142 8498 8511 8513
subst 5870 8499 8459 8505 8514
refl 3642
law 8516
subst 8497 238 8459 8515 8517
subst 8458 8461 8448 8494 8518
subst 8457 3642 8448 8519 8517
refl 8450
law 8521
subst 8456 8448 3642 8520 8522
+ 8430 8441
s 8524
+ 8432 8444
s 8526
= 8527 208
= 1 8452
* 8451 1
* 4585 1
* 3555 1
+ 8531 8532
= 8530 8533
+ 8401 5
* 8535 1
* 8401 1
+ 8537 59
= 8536 8538
all 8539
spec 80 2702 1235
spec 8540 845 8541
spec 8534 8421 8542
refl 8449
law 8544
subst 8529 8449 8524 8543 8545
refl 8525
law 8547
subst 8528 8524 8449 8546 8548
addS 8430 8441
law 8550
subst 8447 8525 8450 8549 8551
subst 8447 8450 8426 8523 8552
+ 8432 208
= 8439 8554
= 1 8444
= 8444 1
* 183 1240
* 485 8420
* 8558 8559
* 376 8412
* 1 8561
= 8562 8437
* 261 8411
= 1 8564
= 8564 1
* 183 5
* 261 8567
* 261 17
* 238 8569
= 8570 249
refl 8568
law 8572
subst 8571 8567 485 1235 8573
+ 8066 6333
+ 6357 8575
+ 5 8576
= 1 8570
= 8570 1
+ 5 6357
* 6502 8580
* 5839 6340
= 8582 1
+ 8580 8575
+ 6340 1
+ 17 7758
= 8585 8586
spec 5595 6357 5596
spec 8587 8575 8588
* 51 8580
* 127 8580
+ 8590 8591
* 51 6340
* 142 6340
+ 8593 8594
= 8595 1
+ 8580 8591
+ 6340 8594
= 8598 8585
= 8594 1
+ 6333 8066
+ 1 6358
= 7726 8602
spec 15 6333 1235
spec 8603 8066 8604
* 127 6357
+ 163 8606
* 142 6335
+ 161 8608
= 8609 1
+ 6333 8606
+ 6358 8608
= 8612 7726
= 8608 1
* 5 713
* 17 6328
= 8616 70
refl 8615
law 8618
subst 8617 713 6335 6755 8619
* 6333 17
* 6358 1
* 17 6204
= 8622 8623
spec 7794 127 7795
spec 8624 17 8625
* 163 17
* 161 127
= 8628 6850
refl 8627
law 8630
subst 8629 163 6333 7091 8631
= 1 8628
* 161 1
* 142 70
= 8634 8635
spec 7066 5 7067
spec 8636 17 8637
subst 8633 8627 8606 8638 8631
subst 8614 8627 8621 8632 8639
subst 8614 8621 8615 8626 8640
subst 8614 8615 8066 8620 8641
refl 8611
law 8643
subst 8613 8606 8066 8642 8644
+ 1 8608
= 8609 8646
refl 8607
law 8648
subst 8647 163 6333 7091 8649
subst 8610 8611 8601 8645 8650
* 142 25
+ 161 6204
= 8652 8653
* 240 8
+ 6206 5855
= 8655 8656
all 8657
spec 74 127 1235
spec 8658 5 8659
spec 8654 6357 8660
subst 8600 8607 8601 8651 8661
subst 8600 8601 8575 8605 8662
refl 8597
law 8664
subst 8599 8591 8575 8663 8665
+ 1 8594
= 8595 8667
= 8593 1
* 51 6357
+ 357 8670
+ 2582 7137
= 8672 1
+ 5 8670
+ 17 7137
= 8675 25
spec 56 6357 1235
refl 8674
law 8678
subst 8676 8670 6357 8677 8679
+ 1 7137
= 8672 8681
refl 8671
law 8683
subst 8682 357 5 7151 8684
subst 8673 8674 8580 8680 8685
spec 7158 6357 7164
subst 8669 8671 8580 8686 8687
refl 8592
law 8689
subst 8668 8590 8580 8688 8690
subst 8596 8597 8584 8666 8691
spec 7259 8580 7260
subst 8583 8592 8584 8692 8693
subst 8583 8584 8577 8589 8694
* 6502 8567
* 5839 8569
= 8697 7257
= 8569 1
* 8290 5
* 6502 17
= 8701 1
+ 357 69
+ 2582 713
= 8704 1
+ 5 69
+ 17 713
= 8707 25
refl 8706
law 8709
subst 8708 69 6357 7967 8710
= 8704 8091
refl 8703
law 8713
subst 8712 357 5 7151 8714
subst 8705 8706 8580 8711 8715
= 7238 7241
spec 5862 17 5863
spec 8717 5 8718
subst 8702 8703 8580 8716 8719
= 8569 7694
= 261 1
spec 4124 51 4125
= 1 6709
= 6709 1
= 6714 208
add0 17
law 8727
refl 8314
law 8729
subst 8726 8313 17 8728 8730
addS 17 0
law 8732
subst 8725 8314 183 8731 8733
refl 8308
law 8735
subst 8724 8308 183 8734 8736
subst 8722 8308 8290 8723 8737
refl 8567
law 8739
subst 8721 183 8290 8738 8740
subst 8699 8700 8580 8720 8741
refl 8696
law 8743
subst 8698 8567 8580 8742 8744
* 1 8569
= 8570 8746
subst 8747 261 6502 6727 8573
subst 8579 8696 8581 8745 8748
subst 8579 8581 8577 8695 8749
subst 8578 8568 8577 8750 8573
+ 5 6333
* 8290 8752
+ 17 6358
* 6502 8754
= 8755 1
+ 6357 8066
+ 8752 8757
+ 6335 8165
+ 8754 8759
= 8760 1
+ 6333 8757
+ 5 8762
+ 6358 8759
+ 17 8764
= 8765 25
= 8764 1
+ 6357 8601
+ 6358 8165
+ 6335 8769
= 8770 7758
refl 8768
law 8772
subst 8771 8601 8575 8605 8773
+ 6358 7758
+ 6335 7726
= 8775 8776
+ 6473 8
+ 6473 1
+ 5 8779
= 8778 8780
all 8781
spec 34 6333 1235
spec 8782 6357 8783
spec 8777 8066 8784
subst 8767 8768 8576 8774 8785
refl 8763
law 8787
subst 8766 8762 8576 8786 8788
+ 8754 1
+ 17 7726
= 8790 8791
spec 5595 6333 5596
spec 8792 8757 8793
subst 8761 8763 8577 8789 8794
* 51 8752
* 17 8752
+ 8796 8797
* 51 8754
* 127 8754
+ 8799 8800
= 8801 1
+ 8752 8797
+ 8754 8800
= 8804 8790
= 8800 1
+ 69 8201
* 127 6358
+ 713 8808
= 8809 1
+ 6357 8201
+ 6335 8808
= 8812 7758
= 8808 1
* 6357 127
spec 7832 127 7833
* 713 142
= 8817 6196
refl 8211
law 8819
subst 8818 69 6357 7967 8820
= 1 8817
spec 8109 127 8110
subst 8822 8211 8201 8823 8820
subst 8814 8211 8815 8821 8824
subst 8814 8815 8066 8816 8825
refl 8811
law 8827
subst 8813 8201 8066 8826 8828
+ 1 8808
= 8809 8830
refl 8807
law 8832
subst 8831 69 6357 7967 8833
subst 8810 8811 8757 8829 8834
* 127 25
+ 713 657
= 8836 8837
spec 6560 5 6561
spec 8838 6333 8839
subst 8806 8807 8757 8835 8840
refl 8803
law 8842
subst 8805 8797 8757 8841 8843
+ 1 8800
= 8801 8845
= 8799 1
+ 357 7869
* 51 6358
+ 2582 8849
= 8850 1
+ 5 7869
+ 17 8849
= 8853 25
spec 56 6333 1235
refl 8852
law 8856
subst 8854 7869 6333 8855 8857
+ 1 8849
= 8850 8859
refl 8848
law 8861
subst 8860 357 5 7151 8862
subst 8851 8852 8752 8858 8863
spec 7158 6333 7164
subst 8847 8848 8752 8864 8865
refl 8798
law 8867
subst 8846 8796 8752 8866 8868
subst 8802 8803 8758 8844 8869
spec 8717 8752 8718
subst 8756 8798 8758 8870 8871
subst 8756 8758 8577 8795 8872
* 8290 1240
* 6502 8411
= 8875 7238
= 8411 1
* 6502 5
* 5839 17
= 8879 1
+ 357 163
+ 2582 161
= 8882 1
+ 5 163
+ 17 161
= 8885 25
refl 8884
law 8887
subst 8886 163 6333 7091 8888
+ 1 161
= 8882 8890
refl 8881
law 8892
subst 8891 357 5 7151 8893
subst 8883 8884 8752 8889 8894
spec 7259 5 7260
subst 8880 8881 8752 8895 8896
= 8411 7694
refl 1240
law 8899
subst 8898 261 6502 6727 8900
subst 8877 8878 8752 8897 8901
refl 8874
law 8903
subst 8876 1240 8752 8902 8904
* 1 8411
= 8564 8906
refl 8558
law 8908
subst 8907 183 8290 8738 8909
subst 8566 8874 8753 8905 8910
subst 8566 8753 8577 8873 8911
subst 8566 8577 8568 8751 8912
subst 8566 8568 2701 8574 8913
subst 8565 8558 2701 8914 8909
* 4584 1
= 8916 8437
= 1 8561
= 8561 1
* 485 261
* 8920 2701
* 376 238
* 8922 4584
* 1 4584
= 8923 8924
* 376 1
= 8926 8495
spec 66 485 1235
spec 8927 261 8928
refl 8921
law 8930
subst 8925 8920 2701 8929 8931
= 1 8923
* 8922 1
* 376 249
= 8934 8935
* 491 5
* 8937 1
* 491 59
= 8938 8939
all 8940
spec 86 485 1235
spec 8941 261 8942
spec 8936 2701 8943
subst 8933 8921 8559 8944 8931
subst 8919 8921 8378 8932 8945
refl 8559
law 8947
subst 8918 8559 8378 8946 8948
refl 8379
law 8950
subst 8917 8378 8559 8949 8951
subst 8563 2701 8558 8915 8952
* 8411 1
* 3555 8954
* 8564 8926
= 8955 8956
* 3601 59
* 491 1
* 246 8959
= 8958 8960
all 8961
* 241 17
* 8963 59
* 557 70
= 8964 8965
all 8966
all 8967
spec 719 183 1235
spec 8968 485 8969
spec 8962 1240 8970
spec 8957 8420 8971
subst 8557 8560 8379 8953 8972
refl 8441
law 8974
subst 8556 8441 8379 8973 8975
refl 8435
law 8977
subst 8555 8379 8441 8976 8978
subst 8440 8443 8426 8553 8979
+ 8432 1
= 8433 8981
refl 8431
law 8983
subst 8982 8377 8380 1235 8984
subst 8434 8435 8426 8980 8985
+ 8413 1
* 4585 8987
+ 8432 8531
= 8988 8989
* 8401 8
+ 8402 8537
= 8991 8992
all 8993
spec 74 2702 1235
spec 8994 8421 8995
spec 8990 1 8996
subst 8429 8431 8426 8986 8997
mp 8427 8428 8998
intro 8999
mp 8419 8423 9000
intro 9001
mp 8410 1235 9002
intro 9003
gen 9004
mp 8383 8399 9005
intro 9006
dne 9007
mp 8376 1235 9008
intro 9009
gen 9010
mp 8269 8367 9011
intro 9012
dne 9013
mp 8266 1235 9014
intro 9015
gen 9016
mp 233 1235 9017
intro 9018
dne 9019
intro 9020
intro 9021
intro 9022
intro 9023
gen 9024
gen 9025
gen 9026
gen 9027
mp 757 8256 9028
intro 9029
* 6328 69
= 9031 1
* 127 83
* 127 69
* 142 9034
= 9035 1
* 127 6662
* 161 163
= 1 9038
spec 8636 70 8637
refl 715
law 9041
subst 9039 715 9037 9040 9042
= 9035 6204
= 9034 1
* 17 163
= 1 9046
= 9046 1
= 9046 70
refl 6662
law 9050
subst 9049 70 7694 7818 9051
subst 9048 8199 8062 8220 9052
subst 9047 6662 8062 9053 9051
* 17 64
= 8606 1
* 1 69
= 8615 59
refl 9057
law 9059
subst 9058 69 6357 7967 9060
* 7694 5
spec 7810 5 7811
* 70 5
= 8627 7694
refl 9064
law 9066
subst 9065 70 7694 7818 9067
= 1 8627
spec 7793 5 7823
subst 9069 9064 9055 9070 9067
subst 9056 9064 9062 9068 9071
subst 9056 9062 9057 9063 9072
subst 9056 9057 8062 9061 9073
= 9034 657
refl 83
law 9076
subst 9075 59 64 7786 9077
subst 9045 9055 8062 9074 9078
subst 9045 8062 6662 9054 9079
refl 9033
law 9081
subst 9044 83 6662 9080 9082
subst 9036 9037 715 9043 9083
spec 7065 59 7068
subst 9032 9033 715 9084 9085
gen 9086
gen 9087
gen 9088
gen 9089
mp 720 9030 9090
intro 9091
spec 702 1 1235
mp 648 9093 1235
* 183 1
* 17 7691
s 9096
= 9095 9097
imp 9098 89
all 9099
imp 9100 89
s 59
* 6 9102
= 9103 706
spec 9099 9102 1235
s 64
* 208 9106
* 1 1
* 1 9108
s 9109
= 9107 9110
subst 1827 5 208 1235 1829
* 6 5
s 9113
* 389 9114
= 9115 1
+ 9108 9109
+ 9108 9117
+ 9108 9118
+ 1 9119
+ 1 9120
+ 1 9121
+ 51 9122
+ 51 9123
* 208 208
* 208 9125
s 9126
* 6 6
* 6 9128
s 9129
= 1 9130
= 9130 1
+ 9123 51
+ 704 705
+ 704 9134
+ 704 9135
+ 5 9136
+ 5 9137
+ 5 9138
+ 51 9139
+ 9140 51
= 9141 1
+ 9122 51
+ 51 9143
+ 9139 51
+ 51 9145
= 9146 356
= 9145 1
+ 51 9121
+ 1 9149
spec 7194 9121 7196
+ 9121 51
+ 1 9152
+ 9138 51
+ 5 9154
= 9155 8
= 9154 1
+ 51 9120
+ 1 9158
spec 7194 9120 7196
+ 9120 51
+ 1 9161
+ 9137 51
+ 5 9163
= 9164 8
= 9163 1
+ 51 9119
+ 1 9167
spec 7194 9119 7196
+ 9119 51
+ 1 9170
+ 9136 51
+ 5 9172
= 9173 8
= 9172 1
+ 51 9118
+ 9108 9176
+ 704 356
+ 704 1
+ 51 9179
= 9178 9180
+ 7691 8
+ 7691 1
+ 5 9183
= 9182 9184
all 9185
spec 34 9108 1235
spec 9186 51 9187
spec 9181 9118 9188
+ 9118 51
+ 9108 9190
+ 9135 51
+ 704 9192
= 9193 9179
= 9192 1
+ 51 9117
+ 9108 9196
spec 9181 9117 9188
+ 9117 51
+ 9108 9199
+ 9134 51
+ 704 9201
= 9202 9179
= 9201 1
+ 51 9109
+ 9108 9205
spec 9181 9109 9188
+ 9109 51
+ 9108 9208
+ 705 51
+ 704 9210
= 9211 9179
+ 705 1
+ 1 705
= 9213 9214
spec 15 9109 1235
spec 9215 51 9216
refl 9209
law 9218
subst 9212 9208 9205 9217 9219
+ 9134 1
+ 704 9213
= 9221 9222
+ 7691 5
+ 9224 1
= 9225 9182
all 9226
spec 23 9108 1235
spec 9227 9109 9228
spec 9223 51 9229
subst 9204 9209 9206 9220 9230
subst 9204 9206 9196 9207 9231
refl 9200
law 9233
subst 9203 9199 9196 9232 9234
+ 9135 1
+ 704 9221
= 9236 9237
spec 9227 9117 9228
spec 9238 51 9239
subst 9195 9200 9197 9235 9240
subst 9195 9197 9176 9198 9241
refl 9191
law 9243
subst 9194 9190 9176 9242 9244
+ 9136 1
+ 704 9236
= 9246 9247
spec 9227 9118 9228
spec 9248 51 9249
subst 9175 9191 9177 9245 9250
subst 9175 9177 9167 9189 9251
refl 9171
law 9253
subst 9174 9170 9167 9252 9254
+ 9137 1
+ 5 9246
= 9256 9257
spec 22 9119 5638
spec 9258 51 9259
subst 9166 9171 9168 9255 9260
subst 9166 9168 9158 9169 9261
refl 9162
law 9263
subst 9165 9161 9158 9262 9264
+ 9138 1
+ 5 9256
= 9266 9267
spec 22 9120 5638
spec 9268 51 9269
subst 9157 9162 9159 9265 9270
subst 9157 9159 9149 9160 9271
refl 9153
law 9273
subst 9156 9152 9149 9272 9274
+ 9139 1
+ 5 9266
= 9276 9277
spec 22 9121 5638
spec 9278 51 9279
subst 9148 9153 9150 9275 9280
subst 9148 9150 9123 9151 9281
refl 9144
law 9283
subst 9147 9143 9123 9282 9284
+ 9140 1
+ 51 9276
= 9286 9287
spec 7741 9122 7742
spec 9288 51 9289
subst 9142 9144 9124 9285 9290
s 9123
= 1 9141
+ 9123 0
s 9294
+ 9140 0
s 9296
= 9297 208
add0 9123
law 9299
refl 9295
law 9301
subst 9298 9294 9123 9300 9302
addS 9123 0
law 9304
subst 9142 9295 9292 9303 9305
refl 9133
law 9307
subst 9293 9133 9292 9306 9308
= 9130 208
= 9129 1
+ 1 9108
+ 1 9312
+ 51 9313
* 356 9314
+ 5 704
+ 5 9316
+ 51 9317
* 5858 9318
= 9319 1
+ 1 9118
+ 9314 9321
+ 5 9135
+ 9318 9323
= 9324 1
+ 9313 9321
+ 51 9326
+ 9317 9323
+ 51 9328
= 9329 356
= 9328 1
+ 9312 9321
+ 1 9332
+ 9316 9323
+ 5 9334
= 9335 8
= 9334 1
+ 9108 9321
+ 1 9338
+ 704 9323
+ 5 9340
= 9341 8
+ 704 8
+ 5 9179
= 9343 9344
spec 9186 1 9187
spec 9345 9118 9346
refl 9339
law 9348
subst 9342 9338 9120 9347 9349
+ 9316 1
= 9351 9344
spec 22 9108 5638
spec 9352 9321 9353
subst 9337 9339 9121 9350 9354
refl 9333
law 9356
subst 9336 9332 9121 9355 9357
+ 9317 1
+ 5 9351
= 9359 9360
spec 22 9312 5638
spec 9361 9321 9362
subst 9331 9333 9122 9358 9363
refl 9327
law 9365
subst 9330 9326 9122 9364 9366
+ 9318 1
+ 51 9359
= 9368 9369
spec 7741 9313 7742
spec 9370 9321 9371
subst 9325 9327 9123 9367 9372
* 51 9314
* 1 9314
+ 9374 9375
* 51 9318
* 5 9318
+ 9377 9378
= 9379 1
+ 9314 9375
+ 9318 9378
= 9382 9368
= 9378 1
* 1 9313
+ 52 9385
* 5 9317
+ 5690 9387
= 9388 1
+ 1 9385
+ 5 9387
= 9391 8
= 9387 1
* 1 9312
+ 9108 9394
* 5 9316
+ 704 9396
= 9397 9179
* 5 8
+ 704 59
= 9399 9400
spec 73 1 5744
spec 9401 9108 9402
refl 9395
law 9404
subst 9398 9394 9117 9403 9405
spec 9401 9312 9402
subst 9393 9395 9118 9406 9407
refl 9390
law 9409
subst 9392 9385 9118 9408 9410
+ 1 9387
= 9388 9412
refl 9386
law 9414
subst 9413 52 1 5752 9415
subst 9389 9390 9321 9411 9416
spec 5759 9313 5760
subst 9384 9386 9321 9417 9418
refl 9381
law 9420
subst 9383 9375 9321 9419 9421
+ 1 9378
= 9379 9423
= 9377 1
* 51 9313
+ 7866 9426
* 51 9317
+ 7866 9428
= 9429 1
+ 51 9426
+ 51 9428
= 9432 356
= 9428 1
* 51 9312
+ 55 9435
* 51 9316
+ 357 9437
= 9438 1
+ 1 9435
+ 5 9437
= 9441 8
= 9437 1
* 51 9108
+ 55 9444
* 51 704
+ 357 9446
= 9447 1
+ 1 9444
+ 5 9446
= 9450 8
spec 56 9108 1235
refl 9449
law 9453
subst 9451 9444 9108 9452 9454
+ 1 9446
= 9447 9456
refl 9445
law 9458
subst 9457 55 1 6263 9459
subst 9448 9449 9312 9455 9460
spec 7162 1 7163
spec 7161 9108 9462
subst 9443 9445 9312 9461 9463
refl 9440
law 9465
subst 9442 9435 9312 9464 9466
+ 1 9437
= 9438 9468
refl 9436
law 9470
subst 9469 55 1 6263 9471
subst 9439 9440 9313 9467 9472
spec 7161 9312 9462
subst 9434 9436 9313 9473 9474
refl 9431
law 9476
subst 9433 9426 9313 9475 9477
+ 1 9428
= 9429 9479
refl 9427
law 9481
subst 9480 7866 51 7881 9482
subst 9430 9431 9314 9478 9483
spec 7888 9313 7889
subst 9425 9427 9314 9484 9485
refl 9376
law 9487
subst 9424 9374 9314 9486 9488
subst 9380 9381 9322 9422 9489
spec 5862 1 5863
spec 5861 9314 9491
subst 9320 9376 9322 9490 9492
subst 9320 9322 9123 9373 9493
* 356 9125
* 5858 9128
= 9496 5859
= 9128 1
* 356 356
* 5858 5858
= 9500 1
+ 356 9312
spec 7740 9312 8334
* 1 356
+ 7886 9504
* 51 5858
* 5 5858
+ 9506 9507
= 9508 1
+ 356 9504
+ 5858 9507
= 9511 7739
= 9507 1
+ 52 9108
+ 5690 704
+ 1 704
= 9515 9516
refl 9514
law 9518
subst 9517 52 1 5752 9519
spec 5759 1 5760
subst 9513 9514 9312 9520 9521
refl 9510
law 9523
subst 9512 9504 9312 9522 9524
+ 1 9507
= 9508 9526
= 9506 1
+ 7866 357
= 9529 1
+ 51 55
+ 51 357
= 9532 356
refl 9531
law 9534
subst 9533 55 1 6263 9535
+ 1 357
= 9529 9537
refl 7887
law 9539
subst 9538 7866 51 7881 9540
subst 9530 9531 356 9536 9541
spec 7888 1 7889
subst 9528 7887 356 9542 9543
refl 9505
law 9545
subst 9527 7886 356 9544 9546
subst 9509 9510 9502 9525 9547
spec 5861 356 9491
subst 9501 9505 9502 9548 9549
subst 9501 9502 9314 9503 9550
* 356 208
* 5858 6
= 9553 5859
refl 9552
law 9555
subst 9554 208 356 8356 9556
* 1 6
= 9128 9558
refl 9125
law 9560
subst 9559 208 356 8356 9561
subst 9498 9552 9499 9557 9562
subst 9498 9499 9314 9551 9563
refl 9495
law 9565
subst 9497 9125 9314 9564 9566
* 1 9128
= 9129 9568
refl 9126
law 9570
subst 9569 208 356 8356 9571
subst 9311 9495 9315 9567 9572
subst 9311 9315 9123 9494 9573
refl 9127
law 9575
subst 9310 9126 9123 9574 9576
subst 9132 9292 9133 9309 9577
subst 9132 9133 9124 9291 9578
subst 9131 9127 9124 9579 9576
+ 51 356
+ 51 9312
* 9581 9582
+ 51 5858
+ 51 9316
* 9584 9585
= 9586 1
+ 1 9321
+ 51 9588
+ 9582 9589
+ 5 9323
+ 51 9591
+ 9585 9592
= 9593 1
+ 9312 9589
+ 51 9595
+ 9316 9592
+ 51 9597
= 9598 356
= 9597 1
+ 9108 9589
+ 1 9601
+ 704 9592
+ 5 9603
= 9604 8
= 9603 1
+ 9108 9588
+ 51 9607
+ 704 9591
+ 51 9609
= 9610 356
= 9609 1
spec 9345 9321 9346
subst 9612 9339 9121 9350 9613
refl 9608
law 9615
subst 9611 9607 9121 9614 9616
spec 9181 9588 9188
subst 9606 9608 9149 9617 9618
refl 9602
law 9620
subst 9605 9601 9149 9619 9621
spec 9352 9589 9353
subst 9600 9602 9150 9622 9623
subst 9600 9150 9123 9151 9624
refl 9596
law 9626
subst 9599 9595 9123 9625 9627
+ 9585 1
+ 51 9351
= 9629 9630
spec 7741 9312 7742
spec 9631 9589 9632
subst 9594 9596 9124 9628 9633
* 51 9582
* 356 9582
+ 9635 9636
* 51 9585
* 5858 9585
+ 9638 9639
= 9640 1
+ 9582 9636
+ 9585 9639
= 9643 9629
= 9639 1
+ 1 9117
+ 9582 9646
+ 5 9134
+ 9585 9648
= 9649 1
+ 9312 9646
+ 51 9651
+ 9316 9648
+ 51 9653
= 9654 356
= 9653 1
+ 9108 9646
+ 1 9657
+ 704 9648
+ 5 9659
= 9660 8
spec 9345 9117 9346
refl 9658
law 9663
subst 9661 9657 9321 9662 9664
spec 9352 9646 9353
subst 9656 9658 9588 9665 9666
refl 9652
law 9668
subst 9655 9651 9588 9667 9669
spec 9631 9646 9632
subst 9650 9652 9589 9670 9671
* 1 9582
+ 9635 9673
* 5 9585
+ 9638 9675
= 9676 1
+ 9582 9673
+ 9585 9675
= 9679 9629
= 9675 1
+ 52 9394
+ 5690 9396
= 9683 1
+ 1 9394
+ 5 9396
= 9686 8
refl 9685
law 9688
subst 9687 9394 9117 9403 9689
+ 1 9396
= 9683 9691
refl 9682
law 9693
subst 9692 52 1 5752 9694
subst 9684 9685 9646 9690 9695
spec 5759 9312 5760
subst 9681 9682 9646 9696 9697
refl 9678
law 9699
subst 9680 9673 9646 9698 9700
+ 1 9675
= 9676 9702
= 9638 1
+ 7866 9435
+ 7866 9437
= 9706 1
+ 51 9435
+ 51 9437
= 9709 356
refl 9708
law 9711
subst 9710 9435 9312 9464 9712
= 9706 9468
refl 9705
law 9715
subst 9714 7866 51 7881 9716
subst 9707 9708 9582 9713 9717
spec 7888 9312 7889
subst 9704 9705 9582 9718 9719
refl 9674
law 9721
subst 9703 9635 9582 9720 9722
subst 9677 9678 9647 9701 9723
spec 5861 9582 9491
subst 9645 9674 9647 9724 9725
subst 9645 9647 9589 9672 9726
refl 9642
law 9728
subst 9644 9636 9589 9727 9729
+ 1 9639
= 9640 9731
refl 9637
law 9733
subst 9732 9635 9582 9720 9734
subst 9641 9642 9590 9730 9735
* 9584 1
+ 55 5859
= 9737 9738
spec 5862 356 5863
spec 9739 9582 9740
subst 9587 9637 9590 9736 9741
subst 9587 9590 9124 9634 9742
* 208 1
s 9744
* 9581 9745
* 9584 9114
= 9747 9737
= 9114 1
+ 9312 51
+ 9316 51
= 9751 1
+ 51 9108
+ 1 9753
spec 7194 9108 7196
+ 9108 51
+ 1 9756
+ 704 51
+ 5 9758
= 9759 8
= 9179 9516
spec 15 9108 1235
spec 9761 51 9762
refl 9757
law 9764
subst 9760 9756 9753 9763 9765
spec 9352 51 9353
subst 9752 9757 9754 9766 9767
subst 9752 9754 9582 9755 9768
s 9312
= 1 9751
+ 9312 0
s 9772
+ 9316 0
s 9774
= 9775 208
add0 9312
law 9777
refl 9773
law 9779
subst 9776 9772 9312 9778 9780
addS 9312 0
law 9782
subst 9752 9773 9770 9781 9783
refl 9750
law 9785
subst 9771 9750 9770 9784 9786
= 9114 208
= 9113 1
* 356 1
* 5858 5
= 9791 1
+ 55 9108
+ 357 704
= 9794 9516
refl 9793
law 9796
subst 9795 55 1 6263 9797
spec 5861 1 9491
subst 9792 9793 9312 9798 9799
= 9113 64
refl 9744
law 9802
subst 9801 208 356 8356 9803
subst 9789 9790 9312 9800 9804
refl 9745
law 9806
subst 9788 9744 9312 9805 9807
subst 9749 9770 9750 9787 9808
subst 9749 9750 9582 9769 9809
refl 9746
law 9811
subst 9748 9745 9582 9810 9812
* 1 9114
= 9115 9814
s 208
= 389 1
+ 356 51
+ 5858 51
= 9819 1
+ 51 8338
+ 51 8306
= 9822 356
refl 9821
law 9824
subst 9823 8338 356 8340 9825
spec 7740 51 8334
subst 9820 9821 9581 9826 9827
s 356
= 1 9819
+ 356 0
s 9831
+ 5858 0
s 9833
= 9834 208
add0 356
law 9836
refl 9832
law 9838
subst 9835 9831 356 9837 9839
addS 356 0
law 9841
subst 9820 9832 9829 9840 9842
refl 9818
law 9844
subst 9830 9818 9829 9843 9845
= 389 208
refl 9816
law 9848
subst 9847 208 356 8356 9849
subst 9817 9829 9818 9846 9850
subst 9817 9818 9581 9828 9851
* 9816 9745
refl 9853
law 9854
subst 9815 9816 9581 9852 9855
subst 9116 9746 9583 9813 9856
subst 9116 9583 9124 9743 9857
subst 9116 9124 9127 9580 9858
subst 9111 208 5 9112 9859
mp 9104 9105 9860
intro 9861
mp 9101 1235 9862
intro 9863
gen 9864
mp 211 9094 9865
intro 9866
dne 9867
intro 9868
gen 9869
mp 712 9092 9870
intro 9871
spec 213 1 1235
imp 648 1929
spec 204 0 1235
spec 9874 1 9875
mp 648 9876 1235
mp 1928 9877 1851
intro 9878
mp 207 9873 9879
intro 9880
gen 9881
mp 703 9872 9882
intro 9883
= 8 261
imp 9885 89
all 9886
imp 9887 89
imp 9888 687
imp 648 9889
all 9890
imp 9891 691
imp 9892 89
imp 9893 89
imp 648 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 699 9899
all 9900
= 8 0
imp 9902 89
all 9903
imp 9904 89
imp 9905 687
imp 648 9906
all 9907
imp 9908 215
imp 9909 89
imp 9910 89
imp 648 9911
imp 9912 89
imp 9913 89
all 9914
imp 9915 89
ind 699
= 59 183
imp 9918 89
all 9919
imp 9920 89
imp 9905 9921
imp 648 9922
all 9923
imp 117 89
imp 9924 9925
imp 9926 89
imp 9927 89
imp 460 9928
imp 9929 89
spec 9914 208 1235
mp 460 1235 8271
= 356 0
imp 9933 89
all 9934
imp 9935 89
spec 196 0 1235
imp 123 648
imp 644 9938
all 9939
spec 140 51 1235
spec 9940 1 9941
spec 9939 0 9942
mp 648 9943 1235
mp 9905 9944 1235
mp 9936 9937 9945
intro 9946
dne 9947
intro 9948
intro 9949
gen 9950
mp 9924 1235 9951
mp 117 9952 4961
intro 9953
mp 9927 9932 9954
intro 9955
mp 9930 9931 9956
intro 9957
mp 9916 9917 9958
= 8 238
imp 9960 89
all 9961
imp 9962 89
imp 9963 687
imp 648 9964
all 9965
imp 892 89
imp 9966 9967
imp 9968 89
imp 9969 89
imp 648 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
* 5 183
= 356 9976
imp 9977 89
all 9978
imp 9979 89
* 17 261
= 59 9981
imp 9982 89
all 9983
imp 9984 89
imp 9888 9985
imp 648 9986
all 9987
= 128 9976
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9988 9993
imp 9994 89
imp 9995 89
imp 9980 9996
imp 9997 89
spec 9973 9558 1235
= 356 183
imp 10000 89
all 10001
imp 10002 89
spec 655 1 1235
spec 654 6 10004
mp 648 10005 1235
spec 460 5 1235
mp 10003 10006 10007
mp 9980 1235 10008
= 1 183
imp 10010 89
= 70 127
imp 10012 89
all 10013
imp 10014 89
= 70 163
imp 10016 89
all 10017
imp 10018 89
imp 10015 10019
spec 668 1 1235
spec 667 5 10021
spec 10020 183 10022
imp 728 384
imp 648 10024
spec 10025 1 1235
mp 648 10026 1235
spec 670 17 7573
spec 224 183 7571
mp 9888 10029 1235
mp 10011 10030 1235
mp 278 10028 10031
mp 683 10027 10032
mp 687 10023 10033
mp 9985 1235 10034
intro 10035
= 64 9976
spec 9983 5 1235
= 7694 9981
subst 1826 1 183 1235 1842
* 1 261
= 266 10041
spec 66 183 1235
spec 10042 5 10043
subst 10039 183 1 10040 10044
mp 10037 10038 10045
intro 10046
mp 9985 1235 10047
intro 10048
mp 10011 10036 10049
intro 10050
dne 10051
intro 10052
intro 10053
gen 10054
mp 9988 1235 10055
= 8 9976
imp 10057 89
all 10058
imp 10059 89
spec 1916 1 1917
spec 5141 9558 10061
mp 136 10062 1235
spec 678 1 1235
spec 677 6 10064
mp 10003 10065 10007
mp 10060 10063 10066
mp 9992 10056 10067
intro 10068
mp 9995 10009 10069
intro 10070
mp 9998 9999 10071
intro 10072
intro 10073
mp 136 1235 1235
intro 10075
intro 10076
mp 692 1235 10077
intro 10078
dne 10079
mp 136 10074 10080
intro 10081
mp 690 1235 1235
intro 10083
intro 10084
mp 692 1235 10085
intro 10086
dne 10087
mp 690 10082 10088
intro 10089
mp 693 1235 1235
intro 10091
intro 10092
mp 695 1235 10093
intro 10094
dne 10095
mp 693 10090 10096
intro 10097
mp 695 1235 4298
intro 10099
dne 10100
mp 648 10098 10101
intro 10102
mp 696 10103 1235
mp 9975 1235 10104
intro 10105
gen 10106
mp 698 1235 10107
intro 10108
dne 10109
intro 10110
gen 10111
mp 9901 9959 10112
gen 10113
mp 701 9884 10114
intro 10115
+ 5693 1
= 10117 69
imp 10118 89
all 10119
imp 10120 89
= 25 5693
imp 10122 89
all 10123
imp 10124 89
= 128 6547
imp 10126 89
all 10127
imp 10128 89
+ 6547 1
= 10130 5
imp 10131 89
all 10132
imp 10133 89
imp 10134 136
imp 10129 10135
spec 5142 5690 5143
spec 10136 59 10137
= 5 5690
imp 1803 136
spec 125 5 1235
spec 10140 5690 10141
= 1 5693
refl 5690
law 10144
subst 10143 5690 5 5716 10145
mp 10139 10142 10146
mp 10125 10138 10147
= 10130 163
imp 10149 89
all 10150
imp 10151 89
imp 648 10152
imp 7384 10153
= 162 1920
imp 10155 89
all 10156
imp 10157 89
imp 123 10158
imp 5192 10159
all 10160
= 1905 127
imp 10162 89
all 10163
imp 10164 89
* 240 17
+ 10166 1
= 10167 163
imp 10168 89
all 10169
imp 10170 89
imp 123 10171
imp 10165 10172
all 10173
all 10174
spec 172 5 1235
spec 10175 5 10176
spec 10161 51 10177
spec 10154 1 10178
mp 4333 10179 4335
mp 648 10180 1235
mp 10121 10148 10181
intro 10182
gen 10183
gen 10184
mp 679 10116 10185
intro 10186
+ 8308 1
= 10188 8306
imp 10189 89
all 10190
imp 10191 89
= 6425 18
imp 10193 89
all 10194
imp 10195 89
imp 10196 5139
all 10197
spec 181 5 1235
spec 10198 1 10199
spec 179 51 10200
= 184 8306
imp 10202 89
all 10203
imp 10204 89
= 10188 183
imp 10206 89
all 10207
imp 10208 89
+ 6709 1
= 10210 261
imp 10211 89
all 10212
imp 10213 89
= 10210 5
imp 10215 89
all 10216
imp 10217 89
imp 2163 10218
imp 10214 10219
+ 5871 1
= 10221 17
imp 10222 89
all 10223
imp 10224 89
= 10221 5
imp 10226 89
all 10227
imp 10228 89
imp 123 10229
imp 10225 10230
all 10231
spec 140 8306 1235
spec 10232 6 10233
spec 10220 8338 10234
= 8306 6
imp 8310 10218
spec 125 8306 1235
spec 10237 6 10238
refl 6
law 10240
subst 10010 6 5858 8327 10241
subst 8310 5858 6 10242 8307
mp 10236 10239 10243
mp 10209 10235 10244
= 7 8306
imp 10246 89
all 10247
imp 10248 89
= 429 183
imp 10250 89
all 10251
imp 10252 89
imp 201 2163
imp 10253 10254
spec 2176 208 2177
spec 10255 8338 10256
mp 188 10257 1235
= 208 8338
imp 8337 201
spec 125 208 1235
spec 10260 8338 10261
subst 8341 8338 356 8340 8354
subst 8337 356 8338 10263 8356
mp 10259 10262 10264
mp 10249 10258 10265
mp 10205 10245 10266
mp 10192 10201 10267
intro 10268
gen 10269
gen 10270
mp 672 10187 10271
intro 10272
= 6204 713
imp 10274 89
all 10275
imp 10276 89
* 127 64
= 10278 69
spec 10275 64 1235
* 142 6357
= 10281 1
* 657 5
* 1920 17
= 10284 7694
refl 10283
law 10286
subst 10285 657 17 1235 10287
= 1 10284
spec 7066 1 7067
spec 6592 5 10290
subst 10289 10283 10278 10291 10287
subst 10282 10283 69 10288 10292
mp 10279 10280 10293
intro 10294
mp 10277 1235 10295
intro 10296
gen 10297
mp 660 1235 10298
intro 10299
dne 10300
intro 10301
gen 10302
gen 10303
gen 10304
mp 669 10273 10305
intro 10306
+ 7866 1
= 10308 69
imp 10309 89
all 10310
imp 10311 89
= 356 7866
imp 10313 89
all 10314
imp 10315 89
= 10308 5
imp 10317 89
all 10318
imp 10319 89
imp 10320 648
imp 10316 10321
spec 9940 7866 9941
spec 10322 59 10323
= 51 7866
imp 1737 648
spec 125 51 1235
spec 10326 7866 10327
= 1 7866
refl 7866
law 10330
subst 10329 7866 51 7881 10331
mp 10325 10328 10332
mp 10316 10324 10333
= 10308 163
imp 10335 89
all 10336
imp 10337 89
imp 648 10338
imp 830 10339
= 5211 1920
imp 10341 89
all 10342
imp 10343 89
imp 123 10344
imp 724 10345
all 10346
spec 5226 5 5227
spec 10347 51 10348
spec 10340 1 10349
mp 644 10350 1235
mp 648 10351 1235
mp 10312 10334 10352
intro 10353
intro 10354
gen 10355
gen 10356
mp 656 10307 10357
intro 10358
= 429 2212
imp 10360 89
all 10361
imp 10362 89
+ 2217 127
= 17 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10363 10369
imp 10370 89
imp 10371 89
imp 2209 10372
imp 10373 89
imp 10374 89
imp 371 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 119
imp 2237 10384
all 10385
all 10386
imp 638 10387
all 10388
imp 375 504
all 10390
all 10391
= 239 358
imp 10393 89
all 10394
imp 10395 89
+ 363 142
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 10404 89
imp 10392 10405
imp 10406 89
imp 10407 89
imp 371 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 10392 442
imp 10417 89
imp 10418 89
imp 371 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 119
imp 10416 10428
all 10429
all 10430
ind 638
imp 375 553
all 10433
all 10434
imp 10435 442
imp 10436 89
imp 10437 89
imp 371 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 10443 89
all 10444
imp 10445 89
imp 10446 206
spec 455 17 1235
spec 10447 1 10448
mp 10427 10449 1235
subst 1826 1 0 10450 1842
spec 10447 5 10448
mp 10416 10452 1235
subst 1803 0 1 10451 10453
intro 10454
intro 10455
gen 10456
gen 10457
mp 10431 10432 10458
imp 2610 2256
all 10460
all 10461
= 429 3944
imp 10463 89
all 10464
imp 10465 89
+ 3949 127
= 17 10467
imp 10468 89
all 10469
imp 10470 89
imp 10471 89
imp 10466 10472
imp 10473 89
imp 10474 89
imp 10462 10475
imp 10476 89
imp 10477 89
imp 371 10478
imp 10479 89
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 587 385
imp 1069 10487
all 10488
= 17 208
imp 10489 10490
imp 10489 89
imp 10492 1803
imp 10493 89
imp 10491 10494
imp 10495 89
imp 10496 89
imp 10486 10497
imp 10498 89
imp 10499 89
all 10500
= 429 2263
imp 10502 89
all 10503
imp 10504 89
+ 2268 127
= 17 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 10505 10511
imp 10512 89
imp 10513 89
imp 2259 10514
imp 10515 89
imp 10516 89
imp 371 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
all 10523
imp 10524 89
imp 4150 2387
all 10526
all 10527
= 429 4133
imp 10529 89
all 10530
imp 10531 89
+ 4138 127
= 17 10533
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
imp 10532 10538
imp 10539 89
imp 10540 89
imp 10528 10541
imp 10542 89
imp 10543 89
imp 371 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
all 10550
imp 10551 89
imp 1069 385
imp 380 10553
all 10554
imp 10555 209
imp 10555 89
imp 10557 119
imp 10558 89
imp 10556 10559
imp 10560 89
imp 10561 89
imp 10552 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10525 10567
imp 490 2387
all 10569
all 10570
imp 10571 524
imp 10572 89
imp 10573 89
imp 371 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 539 2434
all 10583
all 10584
imp 10585 572
imp 10586 89
imp 10587 89
imp 371 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
all 10594
imp 10595 89
imp 495 592
all 10597
imp 10598 209
imp 10598 89
imp 10600 119
imp 10601 89
imp 10599 10602
imp 10603 89
imp 10604 89
imp 10596 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10582 10610
all 10611
spec 609 127 1235
spec 10612 17 10613
spec 10568 5 10614
mp 2237 10615 1235
imp 10555 10490
imp 10557 1803
imp 10618 89
imp 10617 10619
imp 10620 89
imp 10621 89
imp 10552 10622
imp 10623 89
imp 10624 89
all 10625
= 239 2263
imp 10627 89
all 10628
imp 10629 89
+ 2268 142
= 17 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
imp 10638 89
imp 2259 10639
imp 10640 89
imp 10641 89
imp 371 10642
imp 10643 89
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
all 10648
imp 10649 89
imp 2329 89
imp 2390 10651
imp 10652 89
imp 10653 89
imp 371 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
imp 2741 2434
all 10663
all 10664
* 2238 5
s 10666
= 429 10667
imp 10668 89
all 10669
imp 10670 89
* 1 10667
+ 10672 127
= 17 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 10671 10678
imp 10679 89
imp 10680 89
imp 10665 10681
imp 10682 89
imp 10683 89
imp 371 10684
imp 10685 89
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 2469 209
imp 2484 119
imp 10694 89
imp 10693 10695
imp 10696 89
imp 10697 89
imp 10692 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10662 10703
imp 490 2434
all 10705
all 10706
imp 10707 524
imp 10708 89
imp 10709 89
imp 371 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
= 59 2893
imp 10719 89
all 10720
imp 10721 89
imp 10722 386
all 10723
imp 10724 406
imp 10724 89
imp 10726 420
imp 10727 89
imp 10725 10728
imp 10729 89
imp 307 10730
imp 539 10731
all 10732
all 10733
imp 10734 572
imp 10735 89
imp 10736 89
imp 371 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 544 592
all 10746
imp 10747 209
imp 10747 89
imp 10749 119
imp 10750 89
imp 10748 10751
imp 10752 89
imp 10753 89
imp 10745 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
imp 10718 10759
all 10760
spec 609 142 1235
spec 10761 127 10762
spec 10704 5 10763
mp 10650 10764 1235
= 127 17
mp 10618 1235 1235
intro 10767
intro 10768
mp 10620 1235 10769
intro 10770
dne 10771
mp 10557 10772 1235
subst 5506 17 1 10773 5513
= 239 4133
imp 10775 89
all 10776
imp 10777 89
+ 4138 142
= 17 10779
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
imp 10778 10784
imp 10785 89
imp 10786 89
imp 10528 10787
imp 10788 89
imp 10789 89
imp 371 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
all 10796
imp 10797 89
= 2260 10667
imp 10799 89
all 10800
imp 10801 89
+ 10672 240
= 17 10803
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
imp 10802 10808
imp 10809 89
imp 10810 89
imp 10665 10811
imp 10812 89
imp 10813 89
imp 371 10814
imp 10815 89
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
all 10820
imp 10821 89
imp 10692 1803
imp 10822 10823
= 184 2374
imp 10825 89
all 10826
imp 10827 89
imp 10828 10731
all 10829
all 10830
* 2330 5
s 10832
= 239 10833
imp 10834 89
all 10835
imp 10836 89
* 1 10833
+ 10838 142
= 17 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10837 10844
imp 10845 89
imp 10846 89
imp 10831 10847
imp 10848 89
imp 10849 89
imp 371 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
= 429 10833
imp 10859 89
all 10860
imp 10861 89
+ 10838 127
= 17 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10862 10868
imp 10869 89
imp 10870 89
imp 10831 10871
imp 10872 89
imp 10873 89
imp 371 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 119
imp 10858 10883
all 10884
spec 10885 5 1235
spec 10824 1 10886
mp 10798 10887 1235
mp 10552 10888 1235
subst 1803 1 17 10774 10889
= 127 6
imp 10555 10891
= 127 5
imp 10557 10893
imp 10894 89
imp 10892 10895
mp 10894 1235 1235
intro 10897
intro 10898
mp 10896 1235 10899
intro 10900
dne 10901
mp 10557 10902 1235
subst 4791 5 17 10890 10903
mp 10766 1235 10904
intro 10905
mp 10617 1235 1235
intro 10907
intro 10908
mp 10620 1235 10909
intro 10910
dne 10911
mp 10555 10912 1235
subst 5506 17 208 10913 5513
= 183 208
subst 10915 5 1 10889 10241
subst 8305 208 17 10914 10916
mp 10892 1235 1235
intro 10918
intro 10919
mp 10896 1235 10920
intro 10921
dne 10922
mp 10555 10923 1235
subst 4791 6 17 10917 10924
mp 10766 1235 10925
intro 10926
mp 10557 10906 10927
intro 10928
dne 10929
intro 10930
mp 10621 1235 1235
intro 10932
intro 10933
mp 10623 1235 10934
intro 10935
dne 10936
mp 10621 10931 10937
intro 10938
mp 10552 1235 1235
intro 10940
intro 10941
mp 10623 1235 10942
intro 10943
dne 10944
mp 10552 10939 10945
intro 10946
mp 10624 10947 1235
mp 10766 1235 10948
intro 10949
gen 10950
mp 10626 10765 10951
intro 10952
dne 10953
intro 10954
mp 10496 1235 1235
intro 10956
intro 10957
mp 10498 1235 10958
intro 10959
dne 10960
mp 10496 10955 10961
intro 10962
mp 10486 1235 1235
intro 10964
intro 10965
mp 10498 1235 10966
intro 10967
dne 10968
mp 10486 10963 10969
intro 10970
mp 10499 10971 1235
mp 37 1235 10972
intro 10973
gen 10974
mp 10501 10616 10975
intro 10976
dne 10977
intro 10978
intro 10979
gen 10980
gen 10981
intro 10982
gen 10983
mp 10389 10459 10984
gen 10985
mp 640 10359 10986
intro 10987
imp 10501 89
= 127 208
imp 10555 10990
= 127 1
imp 10557 10992
imp 10993 89
imp 10991 10994
imp 10995 89
imp 10996 89
imp 10552 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
s 8963
= 7 11003
imp 11004 89
all 11005
imp 11006 89
* 1 11003
+ 11008 5
= 127 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11007 11014
imp 11015 89
imp 11016 89
all 11017
imp 2502 89
all 11019
imp 11020 89
all 11021
spec 483 5 1235
spec 11022 1 11023
spec 481 127 11024
= 142 208
imp 2469 11026
imp 2484 4791
imp 11028 89
imp 11027 11029
imp 11030 89
imp 11031 89
imp 10692 11032
imp 11033 89
imp 11034 89
all 11035
imp 11036 89
spec 11035 1 1235
= 142 364
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 362 11043
imp 11044 89
= 485 300
imp 11046 89
all 11047
imp 11048 89
imp 11049 89
imp 298 11050
imp 11051 89
= 485 399
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 397 11057
imp 11058 89
imp 2249 11059
= 485 413
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 412 11065
imp 11066 89
imp 2251 11067
imp 11068 89
imp 11060 11069
imp 11070 89
imp 11052 11071
imp 2610 11072
all 11073
all 11074
= 184 3944
imp 11076 89
all 11077
imp 11078 89
+ 3949 17
= 142 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11079 11085
imp 11086 89
imp 11087 89
imp 11075 11088
imp 11089 89
imp 11090 89
imp 11045 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
spec 10550 17 1235
= 356 2583
imp 11098 89
all 11099
imp 11100 89
+ 2588 0
= 127 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11101 11107
imp 11108 89
* 391 142
s 11110
= 390 11111
imp 11112 89
all 11113
imp 11114 89
* 1 11111
+ 11116 6
= 240 11117
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 11115 11122
imp 11123 89
imp 546 11124
= 7 11111
imp 11126 89
all 11127
imp 11128 89
+ 11116 5
= 240 11130
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11129 11135
imp 11136 89
imp 548 11137
imp 11138 89
imp 11125 11139
imp 11140 89
imp 1001 11141
imp 539 11142
all 11143
all 11144
imp 11145 11017
imp 11146 89
imp 11147 89
imp 11109 11148
imp 11149 89
spec 11094 5 1235
mp 11109 1235 1235
= 429 2238
imp 11153 89
all 11154
imp 11155 89
imp 2247 592
all 11157
* 1029 240
s 11159
= 390 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 6
= 485 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
imp 11158 11173
imp 11158 89
= 7 11160
imp 11176 89
all 11177
imp 11178 89
+ 11165 5
= 485 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 11179 11185
imp 11186 89
imp 11175 11187
imp 11188 89
imp 11174 11189
imp 11190 89
imp 3640 11191
imp 11156 11192
* 391 485
s 11194
= 390 11195
imp 11196 89
all 11197
imp 11198 89
* 1 11195
+ 11200 6
= 376 11201
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 11199 11206
imp 11207 89
imp 2380 11208
= 7 11195
imp 11210 89
all 11211
imp 11212 89
+ 11200 5
= 376 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 11213 11219
imp 11220 89
imp 2382 11221
imp 11222 89
imp 11209 11223
imp 11224 89
imp 859 11225
imp 2334 11226
all 11227
spec 11228 5 1235
spec 11193 1 11229
= 3867 2202
imp 11231 89
all 11232
imp 11233 89
imp 3887 2163
imp 4177 11235
spec 2176 485 2177
spec 11236 486 11237
mp 539 11238 1235
spec 117 485 1235
mp 11234 11239 11240
mp 2206 11230 11241
mp 1001 11242 1235
intro 11243
intro 11244
gen 11245
gen 11246
mp 11145 1235 11247
mp 11016 11248 1235
intro 11249
mp 11147 11152 11250
intro 11251
mp 11150 11151 11252
intro 11253
mp 11096 11097 11254
intro 11255
mp 10552 1235 11256
* 2210 17
s 11258
= 390 11259
imp 11260 89
all 11261
imp 11262 89
* 1 11259
+ 11264 6
= 127 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11263 11270
imp 11271 89
= 239 11259
imp 11273 89
all 11274
imp 11275 89
+ 11264 142
= 127 11277
imp 11278 89
all 11279
imp 11280 89
imp 11281 89
imp 11276 11282
imp 11283 89
* 2261 127
s 11285
= 2260 11286
imp 11287 89
all 11288
imp 11289 89
* 1 11286
+ 11291 240
= 142 11292
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
imp 11290 11297
imp 11298 89
= 7 11286
imp 11300 89
all 11301
imp 11302 89
+ 11291 5
= 142 11304
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 11303 11309
imp 11310 89
imp 11311 4791
imp 11299 11312
* 2314 142
s 11314
= 184 11315
imp 11316 89
all 11317
imp 11318 89
* 1 11315
+ 11320 17
= 240 11321
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 11319 11326
imp 11327 89
= 7 11315
imp 11329 89
all 11330
imp 11331 89
+ 11320 5
= 240 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11332 11338
imp 11339 89
imp 11340 119
imp 11328 11341
all 11342
imp 3640 119
imp 3628 11344
all 11345
all 11346
= 376 329
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 327 11352
imp 11353 89
= 376 341
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 340 11359
imp 11360 89
imp 11361 119
imp 11354 11362
all 11363
all 11364
all 11365
spec 354 17 1235
spec 11366 5 11367
spec 11347 238 11368
spec 11343 127 11369
spec 11313 208 11370
mp 11284 11371 1235
imp 10555 11272
= 7 11259
imp 11374 89
all 11375
imp 11376 89
+ 11264 5
= 127 11378
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
imp 11377 11383
imp 11384 89
imp 10557 11385
imp 11386 89
imp 11373 11387
= 2260 241
imp 11389 89
all 11390
imp 11391 89
= 2391 486
imp 11393 89
all 11394
imp 11395 89
* 486 127
s 11397
= 7 11398
imp 11399 89
all 11400
imp 11401 89
* 1 11398
+ 11403 5
= 142 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11402 11409
imp 11410 89
= 390 11286
imp 11412 89
all 11413
imp 11414 89
+ 11291 6
= 142 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11415 11421
imp 11422 89
imp 2469 11423
imp 2484 11311
imp 11425 89
imp 11424 11426
imp 11427 89
imp 11411 11428
imp 11396 11429
imp 2206 11142
all 11431
spec 11432 142 1235
spec 11430 1 11433
spec 107 238 1235
mp 11392 11434 11435
mp 11016 11436 1235
mp 11373 1235 1235
intro 11438
intro 11439
mp 11388 11437 11440
intro 11441
dne 11442
mp 10555 11443 1235
mp 11272 11372 11444
intro 11445
mp 10991 1235 11446
spec 11313 1 11370
mp 11284 11448 1235
mp 11386 1235 1235
intro 11450
intro 11451
mp 11388 11437 11452
intro 11453
dne 11454
mp 10557 11455 1235
mp 11385 11449 11456
intro 11457
mp 10993 11447 11458
intro 11459
mp 10996 11257 11460
intro 11461
mp 10999 11038 11462
intro 11463
mp 11037 1235 11464
intro 11465
gen 11466
mp 11018 11025 11467
intro 11468
dne 11469
intro 11470
mp 523 1235 1235
intro 11472
intro 11473
mp 525 1235 11474
intro 11475
dne 11476
mp 523 11471 11477
intro 11478
mp 507 1235 1235
intro 11480
intro 11481
mp 525 1235 11482
intro 11483
dne 11484
mp 507 11479 11485
intro 11486
mp 526 1235 1235
intro 11488
intro 11489
mp 528 1235 11490
intro 11491
dne 11492
mp 526 11487 11493
intro 11494
mp 528 1235 3347
intro 11496
dne 11497
mp 371 11495 11498
intro 11499
mp 529 11500 1235
mp 11002 1235 11501
intro 11502
gen 11503
mp 531 1235 11504
intro 11505
dne 11506
mp 10989 1235 11507
intro 11508
gen 11509
mp 534 1235 11510
intro 11511
dne 11512
intro 11513
gen 11514
gen 11515
gen 11516
mp 610 10988 11517
intro 11518
imp 316 89
all 11520
+ 807 5
= 11522 17
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 340 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
* 208 5
spec 472 11533 1235
spec 11532 17 11534
imp 348 89
all 11536
imp 11537 89
spec 11536 1 1235
= 11522 240
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 340 11544
imp 11545 89
imp 11546 348
* 737 1
+ 11548 5
= 11549 485
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
imp 2292 11554
imp 11555 89
imp 11556 2301
all 11557
= 309 376
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
imp 298 11563
imp 11564 89
= 376 300
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 298 11570
imp 11571 89
imp 11565 11572
all 11573
all 11574
spec 477 127 1235
spec 11575 17 11576
spec 11558 5 11577
spec 11547 1 11578
mp 316 11579 1235
mp 307 11539 11580
intro 11581
mp 11538 1235 11582
intro 11583
gen 11584
mp 11521 11535 11585
intro 11586
dne 11587
gen 11588
gen 11589
gen 11590
mp 484 11519 11591
intro 11592
mp 298 1235 1235
intro 11594
intro 11595
mp 315 1235 11596
intro 11597
dne 11598
mp 298 1235 11599
mp 313 1235 1235
intro 11601
intro 11602
mp 315 1235 11603
intro 11604
dne 11605
spec 331 1 1235
= 240 1
+ 5076 17
= 11609 42
= 807 328
spec 66 294 1235
spec 11611 1 11612
refl 309
law 11614
subst 11610 308 299 11613 11615
= 1 11609
subst 11617 309 142 1235 11615
subst 11608 309 300 11616 11618
mp 301 11607 11619
intro 11620
mp 333 1235 11621
intro 11622
gen 11623
mp 312 11606 11624
intro 11625
dne 11626
mp 304 11600 11627
intro 11628
intro 11629
gen 11630
gen 11631
gen 11632
gen 11633
mp 478 11593 11634
intro 11635
= 279 183
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 278 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 471 11646
all 11647
= 7 183
imp 11649 89
all 11650
imp 11651 89
+ 9095 5
= 11653 0
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 11652 11658
imp 11659 89
imp 11660 89
all 11661
imp 11662 89
ind 471
+ 58 0
= 11665 0
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 460 11670
imp 11671 89
spec 11661 0 1235
* 208 0
+ 11674 0
= 11675 0
spec 11667 0 1235
* 6 0
+ 11678 0
= 11679 1
mul0 208
law 11681
add0 11674
law 11683
subst 11680 11674 0 11682 11684
mp 11676 11677 11685
intro 11686
mp 11669 9932 11687
intro 11688
mp 11672 11673 11689
intro 11690
mp 11663 11664 11691
+ 249 5
= 11693 261
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 7362 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
mp 465 1235 1235
intro 11704
intro 11705
mp 467 1235 11706
intro 11707
dne 11708
+ 8484 5
= 11710 238
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 7449 11715
imp 11716 89
imp 11717 89
all 11718
imp 11719 89
= 6 261
imp 11721 89
= 2626 238
imp 11723 89
all 11724
imp 11725 89
+ 249 183
= 11727 261
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11726 11732
imp 11733 89
spec 11718 6 1235
imp 8305 89
= 1030 5
imp 11737 89
all 11738
imp 11739 89
imp 11736 11740
imp 2163 11741
spec 225 6 1235
spec 11742 261 11743
mp 4341 11744 1235
mp 11722 11745 1235
mp 11726 1235 11746
+ 266 6
= 11748 183
spec 11729 1 1235
+ 246 183
= 11751 1
s 279
+ 246 17
s 11754
= 11755 208
refl 11753
law 11757
subst 11756 279 17 1235 11758
addS 266 5
law 11760
subst 11752 11753 183 11759 11761
mp 11749 11750 11762
intro 11763
mp 11731 11747 11764
intro 11765
mp 11734 11735 11766
intro 11767
mp 11720 1235 11768
intro 11769
+ 249 0
= 11771 261
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 5200 11776
imp 11777 89
spec 11718 0 1235
spec 460 127 1235
mp 5200 1235 11780
* 261 208
+ 11782 0
= 11783 183
spec 11773 208 1235
* 238 6
+ 11786 0
= 11787 1
+ 266 261
+ 246 238
= 11790 1
+ 64 1
+ 64 183
= 11792 11793
= 1 238
subst 10010 6 261 1235 10241
refl 261
law 11797
subst 11795 261 6 11796 11798
+ 58 6
refl 11800
law 11801
subst 11794 6 261 11799 11802
subst 11791 11748 183 11762 11803
mulS 261 1
law 11805
add0 11782
law 11807
subst 11788 11782 11789 11806 11808
subst 11788 11789 183 11804 11809
mp 11784 11785 11810
intro 11811
mp 11775 11781 11812
intro 11813
mp 11778 11779 11814
intro 11815
mp 11720 1235 11816
intro 11817
mp 11722 11770 11818
intro 11819
dne 11820
mp 11720 1235 11821
intro 11822
gen 11823
mp 464 11709 11824
intro 11825
dne 11826
intro 11827
mp 278 1235 1235
intro 11829
intro 11830
mp 467 1235 11831
intro 11832
dne 11833
mp 278 11828 11834
mp 11703 1235 11835
intro 11836
gen 11837
mp 470 1235 11838
intro 11839
dne 11840
intro 11841
gen 11842
mp 11648 11692 11843
gen 11844
mp 473 11636 11845
intro 11846
imp 112 460
spec 190 0 1235
spec 11848 1 11849
mp 112 11850 1934
gen 11851
mp 461 11847 11852
intro 11853
= 17 0
= 239 2583
imp 11856 89
all 11857
imp 11858 89
+ 2588 142
= 127 11860
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 11859 11865
imp 11866 89
imp 2596 10992
imp 11867 11868
= 184 2545
imp 11870 89
all 11871
imp 11872 89
+ 2550 17
= 142 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11873 11879
imp 11880 89
= 7 2545
imp 11882 89
all 11883
imp 11884 89
+ 2550 5
= 142 11886
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
imp 11885 11891
imp 11892 89
imp 11893 119
imp 11881 11894
all 11895
= 485 329
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 327 11901
imp 11902 89
= 485 341
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 340 11908
imp 11909 89
imp 11910 119
imp 11903 11911
all 11912
all 11913
all 11914
spec 354 5 1235
spec 11915 1 11916
spec 352 0 11917
spec 11896 17 11918
spec 11869 0 11919
mp 441 11920 1235
mp 371 11921 1235
intro 11922
mp 441 1235 1235
intro 11924
intro 11925
mp 443 1235 11926
intro 11927
dne 11928
mp 441 11923 11929
intro 11930
mp 428 1235 1235
intro 11932
intro 11933
mp 443 1235 11934
intro 11935
dne 11936
mp 428 11931 11937
intro 11938
mp 444 1235 1235
intro 11940
intro 11941
mp 446 1235 11942
intro 11943
dne 11944
mp 444 11939 11945
intro 11946
mp 446 1235 3347
intro 11948
dne 11949
mp 371 11947 11950
intro 11951
mp 447 11952 1235
mp 11855 1235 11953
intro 11954
gen 11955
mp 449 1235 11956
intro 11957
dne 11958
mp 1801 1235 11959
intro 11960
gen 11961
mp 452 1235 11962
intro 11963
dne 11964
intro 11965
gen 11966
gen 11967
mp 456 11854 11968
intro 11969
+ 807 17
= 11971 240
imp 11972 89
all 11973
imp 11974 89
imp 11975 89
imp 327 11976
imp 11977 89
+ 5253 127
= 11979 485
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 5057 11984
imp 11985 89
= 7 4407
imp 11987 89
all 11988
imp 11989 89
+ 5253 5
= 11991 485
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 11990 11996
imp 11997 89
imp 11998 1803
imp 11986 11999
+ 5265 17
= 12001 376
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 4442 12006
imp 12007 89
= 7 4438
imp 12009 89
all 12010
imp 12011 89
+ 5265 5
= 12013 376
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 12012 12018
imp 12019 89
imp 12020 119
imp 12008 12021
all 12022
= 267 491
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 265 12028
imp 12029 89
= 279 491
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 278 12035
imp 12036 89
imp 12037 119
imp 12030 12038
all 12039
all 12040
spec 291 142 1235
spec 12041 293 12042
spec 12023 5 12043
spec 12000 1 12044
+ 4412 5
= 485 12046
imp 12047 89
all 12048
imp 12049 89
imp 12050 89
imp 11990 12051
imp 12052 89
imp 12053 11998
+ 5287 5
= 12055 376
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 850 12060
imp 12061 89
imp 859 12062
all 12063
= 491 300
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
imp 298 12069
imp 12070 89
= 309 491
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 298 12076
imp 12077 89
imp 12071 12078
all 12079
all 12080
spec 320 142 1235
spec 12081 127 12082
spec 12064 17 12083
spec 12054 5 12084
mp 336 12085 1235
mp 11978 12045 12086
spec 12054 1 12084
mp 348 12088 1235
mp 11546 12087 12089
intro 12090
intro 12091
gen 12092
gen 12093
gen 12094
gen 12095
gen 12096
mp 355 11970 12097
intro 12098
mp 306 1235 11596
intro 12100
dne 12101
mp 298 1235 12102
spec 11973 1 1235
= 11609 1
subst 12105 300 142 4994 11616
mp 310 12104 12106
intro 12107
mp 11975 1235 12108
intro 12109
gen 12110
mp 303 4984 12111
intro 12112
dne 12113
mp 313 12103 12114
intro 12115
intro 12116
gen 12117
gen 12118
gen 12119
gen 12120
mp 321 12099 12121
intro 12122
imp 251 89
all 12124
= 247 11754
= 5642 4123
= 142 127
imp 12127 12128
= 5872 13
= 240 5
imp 12130 12131
all 12132
spec 46 127 1235
spec 12133 17 12134
spec 12129 246 12135
+ 8963 142
= 12137 1
= 485 1
+ 8484 127
+ 8963 127
= 12140 12141
= 429 241
imp 12143 89
all 12144
imp 12145 89
= 239 486
imp 12147 89
all 12148
imp 12149 89
+ 557 127
= 12151 485
+ 8484 142
= 12153 485
imp 12154 219
imp 12152 12155
imp 12150 12156
= 2260 2202
imp 12158 89
all 12159
imp 12160 89
+ 3943 142
= 12162 376
* 486 1
+ 12164 240
= 12165 376
imp 12166 219
imp 12163 12167
imp 12161 12168
all 12169
= 2391 2238
imp 12171 89
all 12172
imp 12173 89
+ 4132 240
= 12175 491
* 2202 1
+ 12177 17
= 12178 491
imp 12179 219
imp 12176 12180
imp 12174 12181
all 12182
all 12183
= 239 2330
imp 12185 89
all 12186
imp 12187 89
+ 10666 127
= 12189 540
* 2238 1
+ 12191 17
= 12192 540
imp 12193 219
imp 12190 12194
imp 12188 12195
all 12196
all 12197
all 12198
= 247 2243
= 250 2243
imp 12201 219
imp 12200 12202
imp 245 12203
all 12204
all 12205
all 12206
all 12207
spec 259 240 1235
spec 12208 142 12209
spec 12199 17 12210
spec 12184 127 12211
spec 12170 1 12212
spec 12157 5 12213
mp 12146 12214 1235
mp 251 12215 1235
mp 248 12216 1235
mp 123 1807 12217
= 2260 486
imp 12219 89
all 12220
imp 12221 89
= 12137 485
= 12140 485
imp 12224 683
imp 12223 12225
imp 12222 12226
= 2391 2202
imp 12228 89
all 12229
imp 12230 89
+ 3943 240
= 12232 376
+ 12164 142
= 12234 376
imp 12235 219
imp 12233 12236
imp 12231 12237
all 12238
= 2438 2238
imp 12240 89
all 12241
imp 12242 89
+ 4132 485
= 12244 491
imp 12245 12180
imp 12243 12246
all 12247
all 12248
spec 12199 127 12210
spec 12249 17 12250
spec 12239 5 12251
spec 12227 1 12252
mp 245 12253 1235
mp 248 12254 1235
mp 251 12255 1235
mp 219 12218 12256
subst 1827 5 1 12257 1829
subst 1826 1 5 12258 1842
refl 11754
law 12260
subst 12142 5 1 12259 12261
= 1 12151
refl 250
law 12264
subst 12263 250 240 1235 12265
subst 12139 250 11754 12262 12266
subst 12138 240 11754 12267 1235
mp 12126 12136 12268
mp 10766 1235 12269
intro 12270
gen 12271
mp 12125 1235 12272
intro 12273
dne 12274
mp 37 1235 12275
intro 12276
gen 12277
mp 270 1235 12278
intro 12279
dne 12280
intro 12281
mp 283 1235 1235
intro 12283
intro 12284
mp 285 1235 12285
intro 12286
dne 12287
mp 283 12282 12288
intro 12289
mp 285 1235 11831
intro 12291
dne 12292
mp 278 12290 12293
intro 12294
mp 286 12295 1235
intro 12296
mp 271 1235 1235
intro 12298
intro 12299
mp 273 1235 12300
intro 12301
dne 12302
mp 271 12297 12303
intro 12304
mp 265 1235 1235
intro 12306
intro 12307
mp 273 1235 12308
intro 12309
dne 12310
mp 265 12305 12311
intro 12312
mp 274 12313 1235
intro 12314
intro 12315
gen 12316
gen 12317
gen 12318
gen 12319
mp 292 12123 12320
intro 12321
s 12137
+ 12323 1
= 12324 12137
imp 12325 89
all 12326
imp 12327 89
spec 196 247 1235
+ 12151 1
= 12330 12137
imp 12331 89
all 12332
imp 12333 89
= 12324 12151
imp 12335 89
all 12336
imp 12337 89
+ 11397 240
s 12339
+ 12340 1
* 486 17
+ 12342 142
= 12341 12343
imp 12344 89
all 12345
imp 12346 89
+ 12343 1
= 12348 5
imp 12349 89
all 12350
imp 12351 89
= 12341 5
imp 12353 89
all 12354
imp 12355 89
imp 12352 12356
imp 12347 12357
* 2202 142
+ 12359 485
s 12360
+ 12361 1
= 12362 17
imp 12363 89
all 12364
imp 12365 89
= 12362 5
imp 12367 89
all 12368
imp 12369 89
imp 123 12370
imp 12366 12371
all 12372
s 247
spec 140 12374 1235
spec 12373 250 12375
spec 12358 247 12376
+ 8963 241
+ 12378 1
= 12379 12151
imp 12380 89
all 12381
imp 12382 89
= 12324 12378
imp 12384 89
all 12385
imp 12386 89
+ 11397 486
= 12341 12388
imp 12389 89
all 12390
imp 12391 89
+ 12388 1
= 12393 5
imp 12394 89
all 12395
imp 12396 89
imp 12397 12356
imp 12392 12398
spec 12373 11790 12375
spec 12399 250 12400
+ 8963 238
+ 12402 1
= 12403 12378
imp 12404 89
all 12405
imp 12406 89
= 12324 12402
imp 12408 89
all 12409
imp 12410 89
+ 11397 241
= 12341 12412
imp 12413 89
all 12414
imp 12415 89
+ 12412 1
= 12417 5
imp 12418 89
all 12419
imp 12420 89
imp 12421 12356
imp 12416 12422
+ 246 261
spec 12373 12424 12375
spec 12423 11790 12425
= 12374 12424
= 12323 1
imp 12428 12356
spec 125 12374 1235
spec 12429 12424 12430
= 1 12402
addS 246 127
law 12433
refl 12424
law 12435
subst 12432 12424 12374 12434 12436
mp 12427 12431 12437
mp 12411 12426 12438
+ 8963 1
= 12440 8963
imp 12441 89
all 12442
imp 12443 89
+ 11397 1
= 12445 11397
imp 12446 89
all 12447
imp 12448 89
= 2260 5
imp 12450 89
all 12451
imp 12452 89
+ 11397 5
= 12417 12454
imp 12455 89
all 12456
imp 12457 89
imp 12453 12458
imp 12449 12459
+ 12359 1
= 12461 12359
imp 12462 89
all 12463
imp 12464 89
+ 12359 17
+ 12466 1
+ 12359 5
= 12467 12468
imp 12469 89
all 12470
imp 12471 89
imp 123 12472
imp 12465 12473
all 12474
+ 3199 1
= 12476 127
imp 12477 89
all 12478
imp 12479 89
+ 3199 17
+ 12481 1
= 12482 150
imp 12483 89
all 12484
imp 12485 89
imp 123 12486
imp 12480 12487
all 12488
all 12489
spec 159 246 1235
spec 12490 246 12491
spec 12475 261 12492
spec 12460 238 12493
spec 107 246 1235
mp 12444 12494 12495
mp 245 12496 1235
mp 12407 12439 12497
mp 12387 12401 12498
+ 557 1
= 12500 12151
imp 12501 89
all 12502
imp 12503 89
= 12379 557
imp 12505 89
all 12506
imp 12507 89
= 12393 12342
imp 12509 89
all 12510
imp 12511 89
+ 12342 1
= 12513 5
imp 12514 89
all 12515
imp 12516 89
imp 12517 12397
imp 12512 12518
+ 12359 2202
+ 12520 1
= 12521 17
imp 12522 89
all 12523
imp 12524 89
= 12521 5
imp 12526 89
all 12527
imp 12528 89
imp 123 12529
imp 12525 12530
all 12531
spec 140 11790 1235
spec 12532 249 12533
spec 12519 250 12534
* 241 183
+ 12536 1
= 12537 557
imp 12538 89
all 12539
imp 12540 89
= 12379 12536
imp 12542 89
all 12543
imp 12544 89
* 486 261
= 12393 12546
imp 12547 89
all 12548
imp 12549 89
+ 12546 1
= 12551 5
imp 12552 89
all 12553
imp 12554 89
imp 12555 12397
imp 12550 12556
spec 12532 11786 12533
spec 12557 249 12558
= 11790 11786
= 12378 1
imp 12561 12397
spec 125 11790 1235
spec 12562 11786 12563
= 1 12536
mulS 238 5
law 12566
refl 11786
law 12568
subst 12565 11786 11790 12567 12569
mp 12560 12564 12570
mp 12545 12559 12571
= 12551 3943
imp 12573 89
all 12574
imp 12575 89
imp 2163 12576
imp 11396 12577
= 2438 2202
imp 12579 89
all 12580
imp 12581 89
* 2202 17
+ 12583 1
= 12584 4132
imp 12585 89
all 12586
imp 12587 89
imp 123 12588
imp 12582 12589
all 12590
= 3098 127
imp 12592 89
all 12593
imp 12594 89
* 2238 17
+ 12596 1
= 12597 163
imp 12598 89
all 12599
imp 12600 89
imp 123 12601
imp 12595 12602
all 12603
all 12604
spec 172 238 1235
spec 12605 238 12606
spec 12591 6 12607
spec 12578 1 12608
mp 11392 12609 11435
mp 201 12610 1235
mp 12541 12572 12611
mp 12508 12535 12612
= 250 250
spec 12502 17 1235
mp 12614 12615 12265
intro 12616
mp 12504 12613 12617
mp 12383 12499 12618
mp 12338 12377 12619
= 250 247
= 12151 1
imp 12622 12352
spec 125 250 1235
spec 12623 247 12624
= 1 12137
refl 247
law 12627
subst 12626 247 240 1235 12628
subst 12622 240 247 12629 1235
mp 12621 12625 12630
mp 12334 12620 12631
mp 12328 12329 12632
intro 12633
imp 219 89
spec 236 1 1235
spec 235 5 12636
mp 12635 12637 1235
mp 201 12634 12638
intro 12639
dne 12640
intro 12641
intro 12642
intro 12643
gen 12644
gen 12645
gen 12646
gen 12647
gen 12648
gen 12649
mp 260 12322 12650
intro 12651
imp 1826 89
spec 224 5 7571
imp 691 683
spec 221 5 1235
spec 12655 1 12656
mp 215 12657 1235
mp 219 12654 12658
spec 10140 1 10141
subst 1826 1 5 1235 1842
mp 119 12660 12661
mp 123 1235 12662
intro 12663
mp 12653 12659 12664
intro 12665
gen 12666
gen 12667
mp 237 12652 12668
intro 12669
spec 2176 1 2177
spec 7339 5 12671
spec 2982 1 2983
mp 123 12673 1235
mp 202 12674 1235
mp 201 12672 12675
mp 219 12676 1235
mp 2150 2151 12677
intro 12678
dne 12679
intro 12680
intro 12681
gen 12682
gen 12683
mp 230 12670 12684
intro 12685
mp 207 9873 1235
= 239 127
imp 12688 89
all 12689
imp 12690 89
spec 12689 1 1235
+ 238 5
= 12693 1
= 1 148
refl 150
law 12696
subst 12695 150 17 1235 12697
subst 5506 17 150 12698 5513
= 12693 143
+ 51 4123
+ 127 208
+ 142 6
= 1 12703
= 12703 1
+ 127 356
+ 142 5858
= 12707 1
+ 51 128
+ 51 3930
= 12710 356
spec 6097 1 6098
refl 12709
law 12713
subst 12711 128 4123 12712 12714
+ 142 356
+ 51 143
= 12716 12717
spec 6109 51 6110
spec 12718 1 12719
subst 12708 12709 12701 12715 12720
= 12703 143
refl 12702
law 12723
subst 12722 208 356 8356 12724
subst 12705 12706 12701 12721 12725
subst 12704 12702 12701 12726 12724
+ 6502 1
+ 5839 5
= 12729 1
+ 5839 1
= 12731 12717
spec 7741 127 7742
spec 12732 1 12733
subst 12730 12709 12701 12715 12734
= 12693 13
refl 429
law 12737
subst 12736 261 6502 6727 12738
subst 12694 12728 12701 12735 12739
subst 12694 12701 12702 12727 12740
subst 12700 208 5 9112 12741
subst 12694 150 17 12699 12742
mp 7334 12692 12743
intro 12744
mp 12691 1235 12745
intro 12746
gen 12747
mp 211 12687 12748
intro 12749
dne 12750
mp 7337 1235 12751
intro 12752
= 127 128
= 1 6713
refl 8313
law 12756
subst 12755 8313 17 8728 12757
subst 12754 0 1 1851 12758
subst 10992 25 5 1235 12759
mp 37 1235 12760
intro 12761
dne 12762
mp 7337 1235 12763
intro 12764
mp 207 12753 12765
intro 12766
dne 12767
mp 7337 1235 12768
intro 12769
gen 12770
mp 122 1235 12771
intro 12772
dne 12773
intro 12774
intro 12775
gen 12776
gen 12777
mp 226 12686 12778
intro 12779
imp 201 89
= 8 183
imp 12782 89
all 12783
imp 12784 89
imp 12781 12785
all 12786
imp 221 12787
all 12788
imp 112 89
imp 12790 9905
all 12791
ind 221
mp 112 1235 1934
intro 12794
dne 12795
intro 12796
gen 12797
mp 12792 12793 12798
= 25 261
imp 12800 89
all 12801
imp 12802 89
spec 190 1 1235
spec 189 17 12804
imp 9967 728
spec 12806 1 1235
= 239 6
imp 12808 89
all 12809
imp 12810 89
imp 892 12811
spec 190 17 1235
spec 12812 1 12813
mp 136 12814 1235
subst 2173 208 5 9112 12815
mp 7337 1235 12816
intro 12817
mp 691 12807 12818
mp 683 12805 12819
subst 9963 208 5 9112 12820
mp 12803 1235 12821
intro 12822
gen 12823
mp 211 12687 12824
intro 12825
dne 12826
mp 12785 1235 12827
intro 12828
spec 112 6 1235
subst 9888 0 1 1851 12830
mp 12785 1235 12831
intro 12832
mp 207 12829 12833
intro 12834
dne 12835
intro 12836
gen 12837
intro 12838
gen 12839
mp 12789 12799 12840
mp 222 12780 12841
intro 12842
= 208 0
imp 12844 89
= 6 208
imp 12846 89
all 12847
imp 12848 89
imp 12845 12849
imp 213 12850
all 12851
= 0 0
imp 12853 89
= 0 208
imp 12855 89
all 12856
imp 12857 89
imp 12854 12858
ind 213
mp 12853 1235 1937
intro 12861
dne 12862
intro 12863
mp 12859 12860 12864
= 208 208
spec 12847 1 1235
refl 208
law 12868
mp 12866 12867 12869
intro 12870
intro 12871
intro 12872
gen 12873
mp 12852 12865 12874
mp 214 12843 12875
intro 12876
mp 201 12672 1235
spec 125 1 1235
spec 124 5 12879
subst 1827 5 1 1235 1829
mp 1826 12880 12881
mp 219 12878 12882
mp 2150 2151 12883
intro 12884
intro 12885
gen 12886
gen 12887
mp 205 12877 12888
intro 12889
nz 1
law 12891
+ 5 208
= 12893 8311
+ 1 6
= 12895 2127
= 6 0
imp 12896 12897
+ 1 183
= 12899 13
= 183 5
imp 12900 12901
all 12902
spec 46 208 1235
spec 12903 0 12904
spec 12898 5 12905
+ 17 6
= 12907 1
= 1 8313
refl 8311
law 12910
subst 12909 8311 5 8317 12911
subst 8289 5 8311 12912 1235
+ 17 5858
= 12914 1
+ 17 356
= 12916 8299
spec 5950 51 5951
spec 12917 1 12918
subst 12915 7193 8286 8297 12919
= 12907 25
refl 12893
law 12922
subst 12921 208 356 8356 12923
subst 12908 7192 8286 12920 12924
subst 12908 8286 7 8332 12925
subst 12908 7 8311 12913 12926
mp 12894 12906 12927
mp 12844 12892 12928
mp 89 1235 12929
intro 12930
gen 12931
mp 194 1235 12932
intro 12933
dne 12934
intro 12935
gen 12936
mp 197 12890 12937
intro 12938
spec 10251 1 1235
+ 261 5
= 12941 208
= 1 150
refl 25
law 12944
subst 12943 25 5 1235 12945
subst 1827 5 25 12946 1829
= 12941 1
+ 51 42
s 25
s 150
= 1 12951
= 12951 1
+ 42 51
+ 5 127
+ 12955 51
= 12956 1
+ 1 8290
spec 7194 17 7196
+ 1 8308
+ 5 6709
= 12961 8
refl 12960
law 12963
subst 12962 8308 8290 8723 12964
+ 12955 1
= 12966 5948
spec 22 17 5638
spec 12967 51 12968
subst 12957 12960 12958 12965 12969
subst 12957 12958 12949 12959 12970
s 42
= 1 12956
+ 42 0
s 12974
+ 12955 0
s 12976
= 12977 208
add0 42
law 12979
refl 12975
law 12981
subst 12978 12974 42 12980 12982
addS 42 0
law 12984
subst 12957 12975 12972 12983 12985
refl 12954
law 12987
subst 12973 12954 12972 12986 12988
= 12951 208
spec 4124 1 4125
refl 12950
law 12992
subst 12990 25 42 12991 12993
subst 12953 12972 12954 12989 12994
subst 12953 12954 12949 12971 12995
subst 12952 12950 12949 12996 12993
+ 6502 5
= 12998 1
+ 51 150
= 13000 356
refl 8299
law 13002
subst 13001 25 42 12991 13003
= 12728 12709
spec 7741 17 7742
spec 13005 1 13006
subst 12999 8299 12949 13004 13007
= 12941 13
refl 184
law 13010
subst 13009 183 8290 8738 13011
subst 12948 8298 12949 13008 13012
subst 12948 12949 12950 12997 13013
subst 12942 25 5 12947 13014
mp 185 12940 13015
intro 13016
mp 10253 1235 13017
intro 13018
gen 13019
mp 122 1235 13020
intro 13021
dne 13022
intro 13023
gen 13024
gen 13025
mp 191 12939 13026
intro 13027
spec 145 1 1235
+ 128 5
= 13030 18
= 6425 128
= 3930 127
imp 13032 13033
= 3796 8
= 3795 5
imp 13035 13036
all 13037
spec 40 128 1235
spec 13038 17 13039
spec 13034 5 13040
+ 3930 17
= 13042 1
+ 1 12955
+ 148 5
= 1 13045
= 13045 1
+ 17 142
+ 13048 5
= 13049 1
+ 5 4123
spec 32 127 5966
+ 17 3930
= 13053 25
refl 5948
law 13055
subst 13054 128 4123 12712 13056
+ 13048 1
+ 17 143
= 13058 13059
spec 5595 127 5596
spec 13060 1 13061
subst 13050 5948 13051 13057 13062
subst 13050 13051 13044 13052 13063
= 13045 13
spec 6097 5 6098
refl 174
law 13067
subst 13065 150 12955 13066 13068
subst 13047 12966 13044 13064 13069
subst 13046 174 13044 13070 13068
+ 4123 5
+ 5 142
+ 13073 17
= 13074 1
+ 1 150
+ 5 148
= 13077 8
refl 13076
law 13079
subst 13078 150 12955 13066 13080
+ 13073 1
= 13082 6118
spec 22 127 5638
spec 13083 5 13084
subst 13075 13076 13044 13081 13085
= 13042 42
refl 13030
law 13088
subst 13087 128 4123 12712 13089
subst 13043 13072 13044 13086 13090
subst 13043 13044 174 13071 13091
subst 13043 174 18 1235 13092
mp 13031 13041 13093
mp 129 13029 13094
intro 13095
mp 147 1235 13096
intro 13097
gen 13098
mp 177 1235 13099
intro 13100
dne 13101
intro 13102
gen 13103
gen 13104
gen 13105
mp 182 13028 13106
intro 13107
* 240 127
+ 13109 1
= 13110 161
imp 13111 89
all 13112
imp 13113 89
* 485 142
+ 13115 1
= 13116 13109
imp 13117 89
all 13118
imp 13119 89
+ 6333 6204
+ 13109 13121
= 13122 161
spec 13118 13121 1235
+ 6358 64
+ 13115 13125
= 13126 6850
= 1 5475
refl 812
law 13129
subst 13128 812 142 1235 13130
subst 4991 142 812 13131 4993
* 5475 5
+ 6358 13133
+ 13115 13134
* 5475 1
= 13135 13136
= 1 3930
refl 128
law 13139
subst 13138 128 17 1235 13140
subst 5506 17 128 13141 5513
= 13135 1
+ 6333 6473
+ 5519 13144
+ 64 13145
* 812 128
* 5475 3930
= 1 13148
= 13148 1
+ 5 240
* 13151 4123
+ 17 485
* 13153 13073
= 13154 1
+ 64 6333
+ 5519 6473
+ 13156 13157
+ 6357 6358
* 142 485
+ 5538 13160
+ 13159 13161
= 13162 1
+ 6333 13157
+ 64 13164
+ 6358 13161
+ 6357 13166
= 13167 6376
+ 6358 5565
+ 5538 7726
= 13169 13170
spec 8782 5519 8783
spec 13171 6473 13172
refl 13165
law 13174
subst 13168 13164 13145 13173 13175
+ 13159 1
+ 6357 7726
= 13177 13178
spec 6493 6333 6494
spec 13179 13157 13180
subst 13163 13165 13146 13176 13181
* 5 4123
* 240 4123
+ 13183 13184
* 17 13073
* 485 13073
+ 13186 13187
= 13188 1
+ 13156 13184
+ 13159 13187
= 13191 13177
= 13187 1
+ 5855 13109
+ 6177 13115
= 13195 1
+ 5519 13109
+ 5538 13115
= 13198 5565
spec 6184 127 6185
refl 13197
law 13201
subst 13199 13109 6473 13200 13202
+ 1 13115
= 13195 13204
refl 13194
law 13206
subst 13205 5855 5519 6186 13207
subst 13196 13197 13157 13203 13208
* 485 8
+ 6177 6183
= 13210 13211
* 376 8
* 376 5
+ 13214 8926
= 13213 13215
all 13216
spec 74 240 1235
spec 13217 1 13218
spec 13212 127 13219
subst 13193 13194 13157 13209 13220
refl 13190
law 13222
subst 13192 13184 13157 13221 13223
+ 1 13187
= 13188 13225
= 13186 1
+ 59 6333
+ 69 6358
= 13229 8602
refl 13228
law 13231
subst 13230 59 64 7786 13232
spec 5707 1 5708
spec 72 127 13234
subst 13227 13228 13156 13233 13235
refl 13185
law 13237
subst 13226 13183 13156 13236 13238
subst 13189 13190 13158 13224 13239
* 13153 1
+ 70 6183
= 13241 13242
* 150 1
+ 657 59
= 13244 13245
all 13246
spec 80 5 1235
spec 13247 240 13248
spec 13243 4123 13249
subst 13155 13185 13158 13240 13250
subst 13155 13158 13146 13182 13251
* 13151 128
* 13153 3930
= 13254 13241
refl 13253
law 13256
subst 13255 128 4123 12712 13257
* 1 3930
= 13148 13259
spec 5801 5 5802
refl 13147
law 13262
subst 13260 812 13151 13261 13263
subst 13150 13253 13152 13258 13264
subst 13150 13152 13146 13252 13265
subst 13149 13147 13146 13266 13263
+ 5519 6333
+ 64 13268
+ 6473 13269
+ 5538 6358
+ 6357 13271
+ 13160 13272
= 13273 1
+ 6473 13268
+ 64 13275
+ 13160 13271
+ 6357 13277
= 13278 6376
= 13277 1
+ 6473 6333
+ 5519 13281
+ 13160 6358
+ 5538 13283
= 13284 5565
+ 13160 1
+ 1 13160
= 13286 13287
spec 15 6473 1235
spec 13288 6333 13289
refl 13282
law 13291
subst 13285 13281 13144 13290 13292
+ 13160 5565
+ 5538 13286
= 13294 13295
* 240 376
+ 13297 8
+ 13297 1
+ 5 13299
= 13298 13300
all 13301
spec 34 6473 1235
spec 13302 5519 13303
spec 13296 6333 13304
subst 13280 13282 13145 13293 13305
refl 13276
law 13307
subst 13279 13275 13145 13306 13308
+ 13160 6376
+ 6357 13286
= 13310 13311
spec 13302 64 13303
spec 13312 13268 13313
subst 13274 13276 13146 13309 13314
* 812 1
+ 6333 13316
+ 6473 13317
+ 13160 13134
= 13319 13286
= 13134 1
+ 64 5519
+ 6333 13322
+ 6357 5538
+ 6358 13324
= 13325 1
+ 6333 5519
+ 64 13327
+ 6358 5538
+ 6357 13329
= 13330 6376
spec 8603 5519 8604
refl 13328
law 13333
subst 13331 13327 13268 13332 13334
+ 6358 6376
= 13336 13178
spec 8782 64 8783
spec 13337 5519 13338
subst 13326 13328 13269 13335 13339
= 13134 7726
= 13133 1
* 13151 1
* 13153 5
= 13344 1
+ 59 5855
+ 69 6177
= 13347 1
+ 64 5855
+ 6357 6177
= 13350 6376
refl 13349
law 13352
subst 13351 5855 5519 6186 13353
= 13347 6190
refl 13346
law 13356
subst 13355 59 64 7786 13357
subst 13348 13349 13322 13354 13358
spec 13243 1 13249
subst 13345 13346 13322 13359 13360
= 13133 64
refl 13316
law 13363
subst 13362 812 13151 13261 13364
subst 13342 13343 13322 13361 13365
refl 13317
law 13367
subst 13341 13316 13322 13366 13368
subst 13321 13323 13269 13340 13369
refl 13318
law 13371
subst 13320 13317 13269 13370 13372
+ 1 13134
= 13135 13374
+ 13109 13317
refl 13376
law 13377
subst 13375 13109 6473 13200 13378
subst 13143 13318 13270 13373 13379
subst 13143 13270 13146 13315 13380
subst 13143 13146 13147 13267 13381
subst 13137 128 17 13142 13382
subst 13127 812 142 13132 13383
mp 13123 13124 13384
intro 13385
mp 13120 1235 13386
intro 13387
gen 13388
mp 131 1235 13389
intro 13390
dne 13391
mp 13114 1235 13392
intro 13393
gen 13394
mp 146 1235 13395
intro 13396
dne 13397
intro 13398
intro 13399
gen 13400
gen 13401
gen 13402
gen 13403
mp 173 13108 13404
intro 13405
+ 240 127
+ 13407 1
= 13408 148
imp 13409 89
all 13410
imp 13411 89
+ 485 142
+ 13413 1
= 13414 13407
imp 13415 89
all 13416
imp 13417 89
+ 13407 8
= 13419 148
spec 13416 8 1235
+ 13413 18
= 13422 4123
+ 5475 1
= 13422 13424
= 13422 1
+ 127 240
+ 5 13427
+ 1 13428
+ 812 128
+ 5475 3930
= 1 13431
= 13431 1
+ 13151 4123
+ 13153 13073
= 13435 1
+ 1 13427
+ 5 13437
spec 32 13427 5966
+ 240 4123
+ 5 13440
+ 485 13073
+ 17 13442
= 13443 25
= 13442 1
+ 1 13407
+ 5 13413
= 13447 8
spec 5801 127 5802
refl 13446
law 13450
subst 13448 13407 13427 13449 13451
+ 485 8
+ 5 3852
= 13453 13454
+ 376 8
+ 5 3867
= 13456 13457
all 13458
spec 34 240 1235
spec 13459 1 13460
spec 13455 127 13461
subst 13445 13446 13437 13452 13462
refl 13441
law 13464
subst 13444 13440 13437 13463 13465
+ 13153 1
+ 17 3852
= 13467 13468
spec 5595 240 5596
spec 13469 4123 13470
subst 13436 13441 13438 13466 13471
subst 13436 13438 13429 13439 13472
+ 13151 128
+ 13153 3930
= 13475 13467
refl 13474
law 13477
subst 13476 128 4123 12712 13478
+ 1 3930
= 13431 13480
refl 13430
law 13482
subst 13481 812 13151 13261 13483
subst 13433 13474 13434 13479 13484
subst 13433 13434 13429 13473 13485
subst 13432 13430 13429 13486 13483
+ 13427 13
+ 142 485
+ 13489 5648
= 13490 1
+ 1 13151
+ 127 13492
+ 5 13153
+ 142 13494
= 13495 1
+ 127 13151
+ 1 13497
+ 142 13153
+ 5 13499
= 13500 8
+ 142 25
= 13502 13059
spec 6109 5 6110
spec 13503 240 13504
refl 13498
law 13506
subst 13501 13497 13428 13505 13507
spec 6119 13151 6120
subst 13496 13498 13429 13508 13509
+ 240 13
+ 127 13511
+ 485 5648
+ 142 13513
= 13514 143
= 13513 1
+ 1 812
+ 5 5475
= 13518 8
refl 13517
law 13520
subst 13519 812 13151 13261 13521
spec 13455 5 13461
subst 13516 13517 13492 13522 13523
refl 13512
law 13525
subst 13515 13511 13492 13524 13526
+ 13489 1
+ 142 3852
= 13528 13529
+ 812 1
= 13531 6106
all 13532
spec 23 127 1235
spec 13533 240 13534
spec 13530 13 13535
subst 13491 13512 13493 13527 13536
subst 13491 13493 13429 13510 13537
+ 13427 8
+ 13489 18
= 13540 13528
refl 13539
law 13542
subst 13541 8 13 5908 13543
+ 1 18
= 13422 13545
refl 13419
law 13547
subst 13546 13407 13427 13449 13548
subst 13426 13539 13488 13544 13549
subst 13426 13488 13429 13538 13550
subst 13426 13429 13430 13487 13551
subst 13425 128 17 13142 13552
subst 13423 812 142 13132 13553
mp 13420 13421 13554
intro 13555
mp 13418 1235 13556
intro 13557
gen 13558
mp 131 1235 13559
intro 13560
dne 13561
mp 13412 1235 13562
intro 13563
gen 13564
mp 146 1235 13565
intro 13566
dne 13567
intro 13568
intro 13569
gen 13570
gen 13571
gen 13572
gen 13573
mp 160 13406 13574
intro 13575
= 6117 17
spec 10163 8 1235
+ 240 18
= 13579 1
= 13579 13
= 1 3795
subst 13582 3930 127 1235 3937
refl 127
law 13584
subst 7527 127 3930 13583 13585
+ 1 13073
+ 3795 5
= 1 13588
= 13588 1
+ 4120 5
= 13591 1
+ 5 5642
spec 32 142 5966
+ 17 812
= 13595 25
spec 5873 1 5874
refl 6118
law 13598
subst 13596 143 5642 13597 13599
+ 4120 1
+ 17 1905
= 13601 13602
spec 5595 142 5596
spec 13603 1 13604
subst 13592 6118 13593 13600 13605
subst 13592 13593 13587 13594 13606
= 13588 13
spec 5873 5 5874
refl 6425
law 13610
subst 13608 3930 13073 13609 13611
subst 13590 13082 13587 13607 13612
subst 13589 6425 13587 13613 13611
+ 142 13
+ 240 5648
= 13616 1
+ 5 3795
= 13618 8
refl 13480
law 13620
subst 13619 3930 13073 13609 13621
all 13455
spec 34 142 1235
spec 13623 1 13624
spec 6108 5 13625
subst 13617 13480 13587 13622 13626
= 13579 1905
refl 6117
law 13629
subst 13628 8 13 5908 13630
subst 13580 13615 13587 13627 13631
subst 13580 13587 6425 13614 13632
subst 13581 3930 127 13586 13633
subst 13580 128 17 13142 13634
mp 13577 13578 13635
intro 13636
mp 10165 1235 13637
intro 13638
gen 13639
mp 131 1235 13640
intro 13641
dne 13642
mp 5139 1235 13643
intro 13644
gen 13645
mp 131 1235 13646
intro 13647
dne 13648
intro 13649
intro 13650
gen 13651
gen 13652
gen 13653
mp 141 13576 13654
intro 13655
= 8311 1
spec 121 0 1235
= 8313 1
subst 13659 5 1 1235 8317
mp 13657 13658 13660
intro 13661
intro 13662
gen 13663
gen 13664
mp 126 13656 13665
intro 13666
= 8338 208
spec 115 51 1235
= 1 6
subst 13670 208 356 8356 12869
subst 8342 356 208 13671 8340
mp 13668 13669 13672
intro 13673
gen 13674
mp 118 13667 13675
intro 13676
spec 110 1 1235
spec 3 1 1235
mp 3 13678 13679
intro 13680
gen 13681
mp 113 13677 13682
intro 13683
= 2127 1
spec 105 0 1235
mp 13685 13686 8346
intro 13687
gen 13688
mp 108 13684 13689
intro 13690
* 1 0
= 13692 0
spec 100 0 1235
mul0 1
law 13695
mp 13693 13694 13696
intro 13697
gen 13698
mp 103 13691 13699
intro 13700
spec 95 1 1235
mp 56 13702 6263
intro 13703
gen 13704
mp 98 13701 13705
intro 13706
spec 90 51 1235
mp 53 13708 5752
intro 13709
gen 13710
mp 93 13707 13711
intro 13712
* 69 208
* 5 208
* 17 13715
= 13714 13716
imp 84 13717
all 13718
* 59 0
* 5 13692
= 13720 13721
ind 84
* 69 0
= 13724 1
* 5 0
= 1951 70
= 1 13726
refl 13692
law 13729
subst 13728 13692 0 13696 13730
refl 13726
law 13732
subst 13727 0 13692 13731 13733
= 1 1951
mul0 5
law 13736
subst 13735 13726 0 13737 13733
subst 1928 13726 13721 13734 13738
mul0 59
law 13740
subst 13725 0 13721 13739 13741
mp 13722 13723 13742
* 713 6
= 13744 1
+ 82 69
* 713 5
+ 13747 713
= 13748 1
+ 83 69
+ 9034 713
= 13751 1
+ 59 5
* 17 13753
+ 69 17
* 127 13755
= 13756 657
* 17 6
= 1 13758
mulS 5 1
law 13760
refl 13715
law 13762
subst 13759 13715 13753 13761 13763
refl 13754
law 13765
subst 13757 13753 13715 13764 13766
= 1 13756
+ 69 1
* 127 13769
+ 9034 657
= 13770 13771
spec 6560 59 6561
spec 13772 5 13773
subst 13768 13754 13750 13774 13766
subst 13752 13754 13716 13767 13775
= 13748 8091
refl 13746
law 13778
subst 13777 82 83 1235 13779
subst 13749 13750 13716 13776 13780
mulS 69 1
law 13782
subst 13745 13746 13716 13781 13783
intro 13784
gen 13785
mp 13719 13743 13786
gen 13787
gen 13788
mp 87 13713 13789
intro 13790
+ 127 17
* 13792 5
= 13793 1
* 1 18
* 5 13792
= 13796 1
+ 7694 64
+ 6333 6357
= 13799 1
+ 70 64
+ 163 6357
= 13802 1886
spec 66 1 1235
spec 65 5 13804
refl 13801
law 13806
subst 13803 64 59 13805 13807
+ 1 6357
= 13799 13809
spec 65 17 13804
refl 13798
law 13812
subst 13810 7694 70 13811 13813
subst 13800 13801 77 13808 13814
* 5 128
+ 6333 59
= 13816 13817
spec 73 17 5744
spec 13818 5 13819
subst 13797 13798 77 13815 13820
* 13792 1
* 1 13792
= 13822 13823
spec 66 18 1235
spec 13824 1 13825
subst 13794 13795 77 13821 13826
gen 13827
gen 13828
gen 13829
mp 81 13791 13830
intro 13831
* 17 12893
* 17 208
+ 69 13834
= 13833 13835
imp 72 13836
all 13837
* 5 2127
+ 59 13726
= 13839 13840
ind 72
* 17 8311
= 13843 1
= 69 1
+ 59 0
+ 69 0
= 13847 13769
refl 13846
law 13849
subst 13848 0 13726 13738 13850
= 1 13847
add0 59
law 13853
subst 13852 13846 59 13854 13850
subst 13845 13846 13840 13851 13855
= 13843 70
refl 13839
law 13858
subst 13857 2127 1 8346 13859
subst 13844 59 13840 13856 13860
mp 13841 13842 13861
* 127 12907
= 13863 1
* 17 9
s 18
* 127 13866
= 13867 1
+ 68 17
* 127 18
+ 13870 127
= 13871 1
+ 71 17
+ 713 163
+ 13874 127
= 13875 1
+ 70 17
+ 69 13877
+ 163 127
+ 713 13879
+ 713 1
= 13880 13881
* 127 6
= 1 13883
mulS 17 1
law 13885
refl 13834
law 13887
subst 13884 13834 13877 13886 13888
refl 13878
law 13890
subst 13882 13877 13834 13889 13891
+ 13874 1
+ 713 1886
= 13893 13894
+ 6328 5
+ 13896 1
+ 6328 8
= 13897 13898
all 13899
spec 23 69 1235
spec 13900 70 13901
spec 13895 17 13902
subst 13876 13878 13835 13892 13903
= 13871 4123
refl 13869
law 13906
subst 13905 68 71 1235 13907
subst 13872 13873 13835 13904 13908
mulS 17 8
law 13910
subst 13868 13869 13835 13909 13911
= 13863 657
addS 5 1
law 13914
refl 13833
law 13916
subst 13913 12893 9 13915 13917
subst 13864 13865 13835 13912 13918
intro 13919
gen 13920
mp 13838 13862 13921
gen 13922
gen 13923
mp 75 13832 13924
intro 13925
= 13715 11533
imp 65 13927
all 13928
= 13692 48
ind 65
= 13726 1
subst 1871 48 0 1869 1873
subst 13932 0 48 13933 13696
mp 13930 13931 13934
= 13758 1
= 13755 1
+ 64 5
* 6 17
= 1 13939
spec 62 1 1235
spec 61 5 13941
refl 11533
law 13943
subst 13940 11533 13938 13942 13944
= 13755 42
refl 13753
law 13947
subst 13946 59 64 1235 13948
subst 13937 13938 11533 13945 13949
subst 13936 13753 11533 13950 13761
intro 13951
gen 13952
mp 13929 13935 13953
gen 13954
mp 67 13926 13955
intro 13956
* 6 208
+ 13715 208
= 13958 13959
imp 61 13960
all 13961
+ 13692 0
= 11674 13963
ind 61
= 11678 1
+ 13726 0
= 1 13967
add0 13692
law 13969
refl 13963
law 13971
subst 13968 13963 13692 13970 13972
subst 1928 13692 13963 13973 13731
subst 13966 0 13963 13974 11682
mp 13964 13965 13975
* 183 6
= 13977 1
+ 8567 183
= 13979 1
+ 60 6
+ 69 5
+ 13982 183
= 13983 1
+ 60 5
s 13985
+ 13982 17
s 13987
= 13988 1
+ 13753 1
s 13990
+ 13755 5
s 13992
= 13993 1
+ 13753 208
+ 13755 6
= 13996 12895
refl 13995
law 13998
subst 13997 13753 13715 13764 13999
= 1 13996
addS 13753 1
law 14002
subst 14001 13995 13991 14003 13999
subst 13994 13995 13959 14000 14004
= 13988 208
+ 13982 1
+ 13769 5
= 14007 14008
+ 795 1
+ 13881 5
= 14010 14011
all 14012
spec 29 59 1235
spec 14013 1 14014
spec 14009 5 14015
refl 13986
law 14017
subst 14006 13985 13990 14016 14018
subst 13989 13991 13959 14005 14019
addS 60 5
law 14021
subst 13984 13986 13959 14020 14022
= 13979 12899
subst 14024 58 60 1235 11802
subst 13980 13981 13959 14023 14025
mulS 6 1
law 14027
subst 13978 11800 13959 14026 14028
intro 14029
gen 14030
mp 13962 13976 14031
gen 14032
mp 63 13957 14033
intro 14034
* 51 208
= 14036 208
imp 56 14037
all 14038
= 2027 0
ind 56
mp 14040 14041 2107
* 51 6
= 14043 1
+ 55 51
+ 357 51
= 14046 1
+ 55 0
s 14048
+ 357 0
s 14050
= 14051 1
s 55
= 358 208
refl 14053
law 14055
subst 14054 55 1 1235 14056
= 14051 208
add0 55
law 14059
refl 14049
law 14061
subst 14058 14048 55 14060 14062
subst 14052 14053 208 14057 14063
addS 55 0
law 14065
subst 14047 14049 208 14064 14066
mulS 51 1
law 14068
subst 14044 14045 208 14067 14069
intro 14070
gen 14071
mp 14039 14042 14072
mp 57 14035 14073
intro 14074
= 5690 1
+ 13692 1
+ 13726 5
= 14078 1
= 14078 13
refl 14077
law 14081
subst 14080 13692 0 13696 14082
subst 14079 2 1 13679 14083
mulS 1 0
law 14085
subst 14076 14077 1 14084 14086
gen 14087
mp 54 14075 14088
intro 14089
* 0 208
= 14091 0
imp 49 14092
all 14093
* 0 0
= 14095 0
ind 49
mul0 0
law 14098
mp 14096 14097 14099
* 0 6
= 14101 1
+ 48 0
+ 1870 0
= 14104 1
add0 48
law 14106
subst 14105 48 0 1235 14107
mulS 0 1
law 14109
subst 14102 14103 0 14108 14110
intro 14111
gen 14112
mp 14094 14100 14113
mp 50 14090 14114
intro 14115
= 128 25
imp 14117 10766
= 143 8
= 142 5
imp 14119 14120
all 14121
spec 40 17 1235
spec 14122 5 14123
spec 14118 1 14124
= 150 1
= 12955 1
spec 14 5 8339
subst 14127 13 8 14128 1235
subst 14126 42 8 14129 12991
mp 36 14125 14130
intro 14131
gen 14132
gen 14133
gen 14134
mp 47 14116 14135
intro 14136
+ 17 208
= 14138 12893
imp 14139 37
imp 38 14140
all 14141
= 8311 2127
imp 14143 119
ind 38
subst 13659 2127 1 8346 1235
subst 1803 8311 1 14146 12912
intro 14147
mp 14144 14145 14148
= 12950 9
inj 25 8
law 14151
+ 127 6
= 14153 1
subst 14154 12893 9 13915 1235
= 1 14153
addS 17 1
law 14157
refl 14138
law 14159
subst 14156 14138 12950 14158 14160
subst 12953 14138 9 14155 14161
mp 14150 14152 14162
mp 36 1235 14163
intro 14164
intro 14165
gen 14166
mp 14142 14149 14167
gen 14168
gen 14169
mp 41 14137 14170
intro 14171
+ 127 18
= 14173 1
+ 13792 5
= 14175 1
+ 5648 1
+ 17 127
+ 14178 1
= 14179 6403
spec 5595 17 5596
spec 14180 1 14181
= 14175 13
spec 4124 5 4125
refl 19
law 14185
subst 14183 18 5648 14184 14186
subst 14176 14177 31 14182 14187
= 1 14175
+ 13792 1
= 14190 6402
spec 6427 5 6428
spec 14191 1 14192
subst 14189 19 20 14193 14186
subst 14174 19 31 14188 14194
gen 14195
gen 14196
gen 14197
mp 35 14172 14198
intro 14199
+ 17 13
+ 150 17
= 1 14202
spec 6427 1 6428
spec 5594 5 14204
refl 26
law 14206
subst 14203 26 14201 14205 14207
= 14173 128
refl 20
law 14210
subst 14209 8 13 5908 14211
subst 14174 14201 26 14208 14212
subst 14176 20 26 14213 14193
gen 14214
gen 14215
gen 14216
mp 30 14200 14217
intro 14218
+ 18 208
+ 17 12893
= 14220 14221
imp 21 14222
all 14223
+ 8 0
+ 5 2127
= 14225 14226
ind 21
+ 18 0
= 14229 1
= 18 25
= 1 8311
refl 2127
law 14233
subst 14232 2127 1 8346 14234
refl 8
law 14236
subst 14231 1 2127 14235 14237
add0 8
law 14239
subst 14230 8 14226 14238 14240
mp 14227 14228 14241
+ 13792 6
= 14243 1
s 19
s 14175
= 14246 1
s 20
s 14173
= 14249 1
+ 17 9
+ 127 13866
= 14252 128
= 1 12907
subst 14254 12893 9 13915 12923
refl 14251
law 14256
subst 14253 9 12893 14255 14257
= 1 14252
addS 17 8
law 14260
subst 14259 14251 14248 14261 14257
subst 14250 14251 14221 14258 14262
= 14246 208
refl 14245
law 14265
subst 14264 19 20 1235 14266
subst 14247 14248 14221 14263 14267
addS 18 1
law 14269
subst 14244 14245 14221 14268 14270
intro 14271
gen 14272
mp 14224 14242 14273
gen 14274
gen 14275
mp 24 14219 14276
intro 14277
= 12893 8281
imp 14 14279
all 14280
= 2127 2
ind 14
+ 0 5
= 1 14284
refl 2
law 14286
subst 14285 2 1 13679 14287
subst 13657 1 2 14288 8346
mp 14282 14283 14289
= 13866 1
s 13
= 1 8284
spec 11 1 1235
spec 10 5 14294
subst 14293 8281 14292 14295 8358
= 13866 208
refl 9
law 14298
subst 14297 8 13 1235 14299
subst 14291 14292 8281 14296 14300
subst 12908 9 8281 14301 13915
intro 14302
gen 14303
mp 14281 14290 14304
gen 14305
mp 16 14278 14306
intro 14307
+ 6 208
s 12893
= 14309 14310
imp 10 14311
all 14312
+ 208 0
= 14314 8343
ind 10
+ 6 0
= 14317 1
subst 12846 1 2127 14235 12869
add0 208
law 14320
subst 14318 208 8343 14319 14321
mp 14315 14316 14322
+ 183 6
= 14324 1
s 7
s 8287
= 14327 1
s 9
s 13866
= 14330 208
refl 14329
law 14332
subst 14331 9 12893 14255 14333
= 14327 208
refl 14326
law 14336
subst 14335 7 9 1235 14337
subst 14328 14329 14310 14334 14338
addS 6 1
law 14340
subst 14325 14326 14310 14339 14341
intro 14342
gen 14343
mp 14313 14323 14344
gen 14345
mp 12 14308 14346
intro 14347
+ 0 208
= 14349 208
imp 3 14350
all 14351
= 2124 0
ind 3
mp 14353 14354 2126
+ 0 6
= 14356 1
s 2
s 14284
= 14359 208
refl 14358
law 14361
subst 14360 2 1 1235 14362
addS 0 1
law 14364
subst 14357 14358 208 14363 14365
intro 14366
gen 14367
mp 14352 14355 14368
mp 4 14348 14369"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 10 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ 0)))) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = (Nat.succ 0)))))) :=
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
