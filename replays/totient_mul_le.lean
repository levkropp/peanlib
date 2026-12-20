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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n7
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
* 4 2
v n8
= 48 49
imp 50 8
all 51
imp 52 8
= 48 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 57 58
imp 53 59
all 60
s 29
+ 62 2
s 22
* 64 31
s 65
= 63 66
imp 67 8
all 68
imp 69 8
* 2 66
+ 71 29
= 38 72
imp 73 8
all 74
imp 75 8
imp 76 8
imp 70 77
imp 78 8
imp 61 79
imp 61 8
= 30 66
imp 82 8
all 83
imp 84 8
+ 71 4
= 38 86
imp 87 8
all 88
imp 89 8
imp 90 8
imp 85 91
imp 92 8
imp 81 93
imp 94 8
imp 80 95
imp 96 8
imp 47 97
imp 28 98
all 99
all 100
s 38
+ 102 2
v n5
s 104
* 105 4
s 106
= 103 107
imp 108 8
all 109
imp 110 8
* 2 107
+ 112 38
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 111 118
imp 119 8
imp 120 8
imp 101 121
imp 122 8
imp 123 8
imp 21 124
imp 125 8
imp 126 8
all 127
imp 128 8
imp 129 8
all 130
imp 131 8
* 49 24
= 23 133
imp 134 8
all 135
imp 136 8
v n9
* 138 49
= 48 139
imp 140 8
all 141
imp 142 8
imp 143 59
all 144
imp 145 79
imp 145 8
imp 147 93
imp 148 8
imp 146 149
imp 150 8
imp 47 151
imp 137 152
all 153
all 154
s 31
+ 156 2
v n6
* 158 104
s 159
* 160 4
s 161
= 157 162
imp 163 8
all 164
imp 165 8
* 2 162
+ 167 31
= 12 168
imp 169 8
all 170
imp 171 8
imp 172 8
imp 166 173
imp 174 8
imp 175 8
imp 155 176
imp 177 8
imp 178 8
imp 21 179
imp 180 8
imp 181 8
all 182
imp 183 8
imp 184 8
all 185
imp 186 8
+ 4 2
* 38 12
= 188 189
imp 190 8
all 191
imp 192 8
imp 187 193
imp 132 194
all 195
all 196
all 197
all 198"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
+ 51 1
* 51 5
s 347
= 346 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 0
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 174 0
imp 362 89
all 363
imp 364 89
v n7
= 59 366
imp 367 89
all 368
imp 369 89
= 59 117
imp 371 89
all 372
imp 373 89
= 1 51
imp 374 375
imp 370 376
all 377
s 6
+ 379 1
s 173
* 381 117
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 6
= 132 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 378 396
imp 378 89
= 7 383
imp 399 89
all 400
imp 401 89
+ 388 5
= 132 403
imp 404 89
all 405
imp 406 89
imp 407 89
imp 402 408
imp 409 89
imp 398 410
imp 411 89
imp 397 412
imp 413 89
imp 297 414
imp 365 415
all 416
all 417
+ 251 1
= 419 348
imp 420 89
all 421
imp 422 89
+ 353 117
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 361 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 196
all 444
all 445
= 346 6
imp 447 89
all 448
imp 449 89
all 450
= 269 17
imp 452 89
all 453
imp 454 89
imp 455 89
imp 268 456
imp 457 89
imp 458 89
all 459
imp 460 89
all 461
all 462
imp 306 297
all 464
all 465
all 466
all 467
imp 297 89
all 469
imp 470 89
all 471
all 472
all 473
v n6
s 475
= 174 476
imp 477 89
all 478
imp 479 89
v n8
= 59 481
imp 482 89
all 483
imp 484 89
imp 485 376
all 486
imp 487 396
imp 487 89
imp 489 410
imp 490 89
imp 488 491
imp 492 89
imp 297 493
imp 480 494
all 495
all 496
s 228
* 498 5
s 499
= 419 500
imp 501 89
all 502
imp 503 89
* 1 500
+ 505 117
= 17 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
imp 513 89
imp 497 514
imp 515 89
imp 516 89
imp 361 517
imp 518 89
imp 519 89
all 520
imp 521 89
imp 522 89
all 523
imp 524 89
= 174 366
imp 526 89
all 527
imp 528 89
v n9
= 59 530
imp 531 89
all 532
imp 533 89
imp 534 376
all 535
imp 536 396
imp 536 89
imp 538 410
imp 539 89
imp 537 540
imp 541 89
imp 297 542
imp 529 543
all 544
all 545
* 231 5
s 547
= 419 548
imp 549 89
all 550
imp 551 89
* 1 548
+ 553 117
= 17 554
imp 555 89
all 556
imp 557 89
imp 558 89
imp 552 559
imp 560 89
imp 561 89
imp 546 562
imp 563 89
imp 564 89
imp 361 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
= 59 230
imp 574 89
all 575
imp 576 89
= 59 132
imp 578 89
all 579
imp 580 89
imp 581 375
imp 577 582
all 583
imp 584 199
imp 584 89
imp 586 109
imp 587 89
imp 585 588
imp 589 89
imp 590 89
imp 573 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 525 596
all 597
all 598
all 599
= 229 548
imp 601 89
all 602
imp 603 89
+ 553 132
= 17 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
imp 612 89
imp 546 613
imp 614 89
imp 615 89
imp 361 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 621 89
all 622
imp 623 89
imp 573 109
imp 624 625
all 626
all 627
all 628
all 629
= 59 475
imp 631 89
all 632
imp 633 89
imp 634 376
all 635
imp 636 396
imp 636 89
imp 638 410
imp 639 89
imp 637 640
imp 641 89
imp 297 642
imp 365 643
all 644
all 645
imp 361 89
imp 646 647
imp 648 89
imp 649 89
imp 361 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
all 658
= 346 17
imp 660 89
all 661
imp 662 89
= 346 5
imp 664 89
all 665
imp 666 89
= 346 69
imp 668 89
all 669
imp 670 89
imp 667 671
imp 663 672
all 673
all 674
* 117 1
= 676 17
imp 677 89
all 678
imp 679 89
= 676 69
imp 681 89
all 682
imp 683 89
imp 680 684
all 685
all 686
all 687
imp 178 113
all 689
all 690
= 25 69
imp 692 89
all 693
imp 694 89
imp 667 695
all 696
all 697
= 8 117
imp 699 89
all 700
imp 701 89
= 59 17
imp 703 89
all 704
imp 705 89
imp 702 706
imp 667 707
all 708
imp 126 89
imp 709 710
imp 711 89
imp 712 89
imp 667 713
imp 714 89
imp 715 89
all 716
imp 717 89
all 718
all 719
imp 667 202
all 721
* 5 5
* 5 723
s 724
= 58 725
imp 726 89
all 727
imp 728 89
imp 667 729
all 730
* 117 17
* 732 59
* 153 70
= 733 734
all 735
all 736
all 737
all 738
= 346 132
imp 740 89
all 741
imp 742 89
= 8 132
imp 744 89
all 745
imp 746 89
imp 747 577
imp 667 748
all 749
= 25 117
imp 751 89
all 752
imp 753 89
* 173 230
s 755
* 756 5
* 251 230
s 758
* 759 1
s 760
= 757 761
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
imp 224 768
imp 754 769
imp 750 770
imp 743 771
all 772
all 773
all 774
all 775
s 70
* 5 777
+ 778 1
* 17 779
s 780
s 69
* 782 777
= 781 783
all 784
all 785
all 786
imp 209 374
imp 667 788
all 789
= 7 117
imp 791 89
all 792
imp 793 89
* 6 132
s 795
* 796 1
* 313 17
s 798
= 797 799
imp 800 89
all 801
imp 802 89
imp 794 803
all 804
imp 805 89
all 806
imp 807 89
imp 790 808
imp 663 809
all 810
all 811
s 256
+ 732 5
* 813 814
+ 17 815
* 1 814
+ 817 17
* 818 251
+ 819 5
= 816 820
all 821
all 822
all 823
all 824
* 313 1
= 826 5
imp 827 89
all 828
imp 829 89
+ 230 5
= 831 319
imp 832 89
all 833
imp 834 89
imp 835 89
imp 317 836
imp 837 89
imp 830 838
imp 326 839
all 840
all 841
all 842
all 843
all 844
= 346 117
imp 846 89
all 847
imp 848 89
imp 702 581
imp 667 850
all 851
= 5 319
imp 853 89
all 854
imp 855 89
imp 856 89
imp 317 857
imp 858 89
= 174 230
imp 860 89
all 861
imp 862 89
* 173 475
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 366 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
= 117 871
imp 879 89
all 880
imp 881 89
imp 882 89
imp 869 883
imp 884 89
imp 878 885
imp 863 886
all 887
all 888
imp 889 89
imp 859 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 702 895
imp 852 896
imp 849 897
all 898
all 899
all 900
all 901
imp 297 747
all 903
all 904
all 905
all 906
= 133 5
imp 908 89
all 909
imp 910 89
* 173 132
s 912
= 7 913
imp 914 89
all 915
imp 916 89
* 1 913
+ 918 5
= 117 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 917 924
imp 925 89
imp 878 926
imp 863 927
all 928
all 929
imp 930 89
all 931
imp 932 89
imp 911 933
imp 709 934
imp 667 935
all 936
all 937
all 938
all 939
s 236
= 419 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 117
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
= 174 475
imp 955 89
all 956
imp 957 89
* 173 366
s 959
= 7 960
imp 961 89
all 962
imp 963 89
* 1 960
+ 965 5
= 481 966
imp 967 89
all 968
imp 969 89
imp 970 89
imp 964 971
imp 972 89
imp 973 297
imp 958 974
all 975
all 976
imp 977 89
imp 954 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
all 986
all 987
all 988
all 989
* 173 481
s 991
= 7 992
imp 993 89
all 994
imp 995 89
* 1 992
+ 997 5
= 530 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 996 1003
imp 1004 89
imp 1005 878
imp 863 1006
all 1007
all 1008
= 174 117
imp 1010 89
all 1011
imp 1012 89
= 230 919
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
imp 917 1018
imp 1019 89
imp 1020 878
imp 1013 1021
imp 1009 1022
all 1023
all 1024
all 1025
all 1026
all 1027
all 1028
all 1029
imp 958 494
all 1031
all 1032
imp 954 89
imp 1033 1034
imp 1035 89
imp 1036 89
imp 361 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 581 376
all 1046
imp 1047 89
imp 1048 525
imp 1045 1049
all 1050
all 1051
all 1052
s 251
+ 1054 1
= 1055 500
imp 1056 89
all 1057
imp 1058 89
+ 505 251
= 17 1060
imp 1061 89
all 1062
imp 1063 89
imp 1064 89
imp 1059 1065
imp 1066 89
imp 1067 89
imp 497 1068
imp 1069 89
imp 1070 89
imp 361 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1047 1079
imp 1045 1080
all 1081
all 1082
all 1083
imp 1045 89
all 1085
imp 1086 89
all 1087
all 1088
s 366
= 174 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 543
all 1095
all 1096
s 231
* 1098 5
s 1099
= 419 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 117
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 89
imp 1097 1114
imp 1115 89
imp 1116 89
imp 361 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
= 1 6
imp 584 1126
= 1 5
imp 586 1128
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1125 1132
imp 624 1133
all 1134
all 1135
all 1136
all 1137
+ 481 475
= 174 1139
imp 1140 89
all 1141
imp 1142 89
v n10
= 59 1144
imp 1145 89
all 1146
imp 1147 89
imp 1148 376
all 1149
imp 1150 396
imp 1150 89
imp 1152 410
imp 1153 89
imp 1151 1154
imp 1155 89
imp 297 1156
imp 1143 1157
all 1158
all 1159
+ 475 132
s 1161
* 1162 5
s 1163
= 419 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 117
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
imp 1177 89
imp 1160 1178
imp 1179 89
imp 1180 89
imp 361 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
+ 117 17
= 8 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 126 1195
imp 1196 89
imp 1189 1197
all 1198
all 1199
imp 1045 1200
all 1201
all 1202
all 1203
= 174 481
imp 1205 89
all 1206
imp 1207 89
imp 1208 1157
all 1209
all 1210
* 476 5
s 1212
= 229 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 132
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1211 1227
imp 1228 89
imp 1229 89
imp 361 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 529 1157
all 1239
all 1240
imp 1241 562
imp 1242 89
imp 1243 89
imp 361 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 113
imp 1238 1253
imp 137 1254
all 1255
all 1256
all 1257
all 1258
all 1259
= 70 5
imp 1261 89
all 1262
imp 1263 89
= 676 5
imp 1265 89
all 1266
imp 1267 89
imp 1264 1268
imp 680 1269
all 1270
all 1271
all 1272
imp 706 375
imp 374 1274
all 1275
imp 581 1274
all 1277
imp 1276 1278
imp 680 1279
all 1280
all 1281
all 1282
* 530 481
= 59 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 376
all 1289
imp 1290 396
imp 1290 89
imp 1292 410
imp 1293 89
imp 1291 1294
imp 1295 89
imp 297 1296
imp 958 1297
all 1298
all 1299
imp 1300 1034
imp 1301 89
imp 1302 89
imp 361 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 573 113
all 1312
imp 1311 1313
all 1314
all 1315
all 1316
all 1317
= 676 18
imp 1319 89
all 1320
imp 1321 89
imp 1268 1322
imp 680 1323
all 1324
all 1325
all 1326
= 8 0
imp 1328 89
all 1329
imp 1330 89
imp 1331 196
all 1332
imp 1322 1268
imp 680 1334
all 1335
all 1336
all 1337
= 59 1190
imp 1339 89
all 1340
imp 1341 89
imp 1342 375
imp 374 1343
all 1344
imp 1345 1276
imp 1276 1345
imp 1347 89
imp 1346 1348
imp 1349 89
all 1350
all 1351
imp 958 415
all 1353
all 1354
imp 1355 1034
imp 1356 89
imp 1357 89
imp 361 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 958 543
all 1367
all 1368
imp 1369 1034
imp 1370 89
imp 1371 89
imp 361 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1143 543
all 1381
all 1382
+ 230 117
s 1384
+ 1385 1
= 1386 1164
imp 1387 89
all 1388
imp 1389 89
+ 1169 1384
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1383 1399
imp 1400 89
imp 1401 89
imp 361 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1380 1410
all 1411
all 1412
imp 1366 1413
all 1414
all 1415
* 230 366
= 174 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 494
all 1422
all 1423
* 117 132
s 1425
+ 1426 1
* 117 230
s 1428
* 1429 5
s 1430
= 1427 1431
imp 1432 89
all 1433
imp 1434 89
* 1 1431
+ 1436 1425
= 17 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
imp 1444 89
imp 1424 1445
imp 1446 89
imp 1447 89
imp 361 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
all 1456
imp 1366 1457
all 1458
all 1459
* 481 366
= 174 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 494
all 1466
all 1467
* 475 132
s 1469
+ 1470 1
* 475 230
s 1472
* 1473 5
s 1474
= 1471 1475
imp 1476 89
all 1477
imp 1478 89
* 1 1475
+ 1480 1469
= 17 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
imp 1488 89
imp 1468 1489
imp 1490 89
imp 1491 89
imp 361 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
= 174 1284
imp 1501 89
all 1502
imp 1503 89
imp 1504 543
all 1505
all 1506
* 366 475
s 1508
* 1509 5
s 1510
= 419 1511
imp 1512 89
all 1513
imp 1514 89
* 1 1511
+ 1516 117
= 17 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1515 1522
imp 1523 89
imp 1524 89
imp 1507 1525
imp 1526 89
imp 1527 89
imp 361 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 113
imp 1465 1297
all 1538
all 1539
= 419 1475
imp 1541 89
all 1542
imp 1543 89
+ 1480 117
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1544 1550
imp 1551 89
imp 1552 89
imp 1540 1553
imp 1554 89
imp 1555 89
imp 361 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
* 1144 530
= 59 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 376
all 1570
imp 1571 396
imp 1571 89
imp 1573 410
imp 1574 89
imp 1572 1575
imp 1576 89
imp 297 1577
imp 1504 1578
all 1579
all 1580
imp 1581 1525
imp 1582 89
imp 1583 89
imp 361 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
= 174 1565
imp 1593 89
all 1594
imp 1595 89
imp 1596 1157
all 1597
all 1598
s 1461
* 1600 5
s 1601
= 419 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 117
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 89
imp 1599 1616
imp 1617 89
imp 1618 89
imp 361 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 113
all 1628
imp 1592 1629
v n11
* 1631 1144
= 59 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 376
all 1637
imp 1638 396
imp 1638 89
imp 1640 410
imp 1641 89
imp 1639 1642
imp 1643 89
imp 297 1644
imp 958 1645
all 1646
all 1647
imp 1648 1034
imp 1649 89
imp 1650 89
imp 361 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
= 59 1631
imp 1660 89
all 1661
imp 1662 89
imp 1663 376
all 1664
imp 1665 396
imp 1665 89
imp 1667 410
imp 1668 89
imp 1666 1669
imp 1670 89
imp 297 1671
imp 529 1672
all 1673
all 1674
imp 1675 562
imp 1676 89
imp 1677 89
imp 361 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 113
all 1687
imp 1659 1688
all 1689
v n12
* 1691 481
= 59 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 376
all 1697
imp 1698 396
imp 1698 89
imp 1700 410
imp 1701 89
imp 1699 1702
imp 1703 89
imp 297 1704
imp 958 1705
all 1706
all 1707
imp 1708 1034
imp 1709 89
imp 1710 89
imp 361 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 1313
all 1720
all 1721
hyp
spec 1317 117 1723
spec 1722 17 1724
spec 1690 732 1725
spec 1630 1 1726
mp 1564 1727 1723
spec 1537 153 1728
* 230 481
= 174 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 543
all 1735
all 1736
+ 1429 1
* 117 475
s 1739
* 1740 5
s 1741
= 1738 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 1428
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 1755 89
imp 1737 1756
imp 1757 89
imp 1758 89
imp 361 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 529 494
all 1768
all 1769
imp 1770 613
imp 1771 89
imp 1772 89
imp 361 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1208 543
all 1782
all 1783
= 419 1213
imp 1785 89
all 1786
imp 1787 89
+ 1218 117
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1788 1794
imp 1795 89
imp 1796 89
imp 1784 1797
imp 1798 89
imp 1799 89
imp 361 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
* 230 530
= 174 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 1157
all 1814
all 1815
* 117 366
s 1817
* 1818 5
s 1819
= 1427 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 1425
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
imp 1833 89
imp 1816 1834
imp 1835 89
imp 1836 89
imp 361 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
all 1845
imp 1808 1846
spec 1459 17 1723
spec 1847 5 1848
mp 1781 1849 1723
spec 1767 117 1850
mp 1500 1729 1851
intro 1852
intro 1853
gen 1854
gen 1855
gen 1856
gen 1857
intro 1858
* 231 366
= 174 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 494
all 1865
all 1866
+ 313 1
* 759 5
s 1869
= 1868 1870
imp 1871 89
all 1872
imp 1873 89
* 1 1870
+ 1875 312
= 17 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 1874 1881
imp 1882 89
imp 1883 89
imp 1867 1884
imp 1885 89
imp 1886 89
imp 361 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1456 1895
all 1896
* 0 475
= 174 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 415
all 1903
all 1904
* 0 117
s 1906
+ 1907 1
* 0 132
s 1909
* 1910 5
s 1911
= 1908 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 1906
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
imp 1925 89
imp 1905 1926
imp 1927 89
imp 1928 89
imp 361 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
ind 1456
imp 863 494
all 1939
all 1940
+ 1910 1
* 251 5
s 1943
= 1942 1944
imp 1945 89
all 1946
imp 1947 89
* 1 1944
+ 1949 1909
= 17 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
imp 1948 1955
imp 1956 89
imp 1957 89
imp 1941 1958
imp 1959 89
imp 1960 89
imp 361 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
* 0 5
* 0 17
= 1 1971
spec 49 5 1723
refl 1970
law 1974
subst 1972 1970 0 1973 1975
imp 365 494
all 1977
all 1978
imp 1979 432
imp 1980 89
imp 1981 89
imp 361 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
= 1 1970
spec 49 1 1723
refl 48
law 1993
subst 1991 48 0 1992 1994
spec 658 5 1723
subst 1990 0 48 1995 1996
subst 1969 0 1970 1976 1997
mp 1937 1938 1998
imp 863 543
all 2000
all 2001
* 228 230
s 2003
+ 2004 1
= 2005 1944
imp 2006 89
all 2007
imp 2008 89
+ 1949 2003
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2009 2015
imp 2016 89
imp 2017 89
imp 2002 2018
imp 2019 89
imp 2020 89
imp 361 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
* 1 17
+ 17 2030
* 198 17
* 5 117
+ 117 2033
= 2034 1
+ 2030 17
* 6 117
= 1 2037
= 2037 1
* 346 17
+ 51 5
* 2041 117
= 2042 1
+ 1 117
= 118 2044
spec 15 17 1723
spec 2045 2030 2046
* 51 17
+ 2048 2030
* 51 117
+ 2050 2033
+ 1 2033
= 2051 2052
spec 56 17 1723
refl 2049
law 2055
subst 2053 2048 17 2054 2056
* 2041 1
+ 55 59
= 2058 2059
all 2060
spec 80 51 1723
spec 2061 1 2062
spec 2060 17 2063
subst 2043 2049 2031 2057 2064
subst 2043 2031 2036 2047 2065
* 1 117
= 2037 2067
= 6 1
+ 1 51
spec 15 1 1723
spec 14 51 2071
+ 5 51
= 1 2073
= 2073 1
+ 1 0
s 2076
+ 5 0
s 2078
= 2079 198
add0 1
law 2081
refl 2077
law 2083
subst 2080 2076 1 2082 2084
addS 1 0
law 2086
subst 2075 2077 198 2085 2087
refl 2070
law 2089
subst 2074 2070 198 2088 2090
subst 2069 2070 346 2072 2091
refl 2032
law 2093
subst 2068 198 346 2092 2094
subst 2039 2040 2036 2066 2095
subst 2038 2032 2036 2096 2094
subst 2035 2036 2032 2097 2047
* 475 481
+ 481 2099
= 174 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 543
all 2105
all 2106
* 132 475
+ 475 2108
s 2109
* 2110 5
s 2111
= 419 2112
imp 2113 89
all 2114
imp 2115 89
* 1 2112
+ 2117 117
= 17 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2116 2123
imp 2124 89
imp 2125 89
imp 2107 2126
imp 2127 89
imp 2128 89
imp 361 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
+ 5 64
* 198 5
* 5 17
+ 17 2140
= 2141 1
+ 64 5
* 6 17
= 1 2144
= 2144 1
* 346 5
* 2041 17
= 2148 1
= 25 42
spec 15 5 1723
spec 2150 64 2151
+ 347 64
+ 2048 2140
+ 1 2140
= 2154 2155
spec 56 5 1723
refl 2153
law 2158
subst 2156 347 5 2157 2159
spec 2060 5 2063
subst 2149 2153 2138 2160 2161
subst 2149 2138 2143 2152 2162
= 2144 2030
refl 2139
law 2165
subst 2164 198 346 2092 2166
subst 2146 2147 2143 2163 2167
subst 2145 2139 2143 2168 2166
subst 2142 2143 2139 2169 2152
= 174 2099
imp 2171 89
all 2172
imp 2173 89
imp 2174 543
all 2175
all 2176
s 2108
* 2178 5
s 2179
= 419 2180
imp 2181 89
all 2182
imp 2183 89
* 1 2180
+ 2185 117
= 17 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2184 2191
imp 2192 89
imp 2193 89
imp 2177 2194
imp 2195 89
imp 2196 89
imp 361 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
= 1386 2112
imp 2206 89
all 2207
imp 2208 89
+ 2117 1384
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 2217 89
imp 2107 2218
imp 2219 89
imp 2220 89
imp 361 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2205 2229
imp 958 1157
all 2231
all 2232
imp 2233 1034
imp 2234 89
imp 2235 89
imp 361 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
+ 530 475
= 174 2245
imp 2246 89
all 2247
imp 2248 89
imp 2249 1157
all 2250
all 2251
+ 475 117
s 2253
+ 2254 1
+ 366 132
s 2256
* 2257 5
s 2258
= 2255 2259
imp 2260 89
all 2261
imp 2262 89
* 1 2259
+ 2264 2253
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2263 2270
imp 2271 89
imp 2272 89
imp 2252 2273
imp 2274 89
imp 2275 89
imp 361 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2244 2284
all 2285
imp 958 1672
all 2287
all 2288
imp 2289 1034
imp 2290 89
imp 2291 89
imp 361 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
+ 1144 475
= 174 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 1672
all 2306
all 2307
+ 481 132
s 2309
* 2310 5
s 2311
= 1386 2312
imp 2313 89
all 2314
imp 2315 89
* 1 2312
+ 2317 1384
= 17 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2316 2323
imp 2324 89
imp 2325 89
imp 2308 2326
imp 2327 89
imp 2328 89
imp 361 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2300 2337
all 2338
all 2339
imp 1808 2340
spec 1415 17 1723
spec 2341 5 2342
mp 1781 2343 1723
spec 2286 2030 2344
spec 2230 64 2345
mp 1456 2346 1723
subst 2137 2138 2139 2170 2347
subst 2029 2031 2032 2098 2348
intro 2349
gen 2350
mp 1897 1999 2351
intro 2352
gen 2353
gen 2354
mp 1460 1859 2355
intro 2356
imp 480 543
all 2358
all 2359
imp 2360 514
imp 2361 89
imp 2362 89
imp 361 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
+ 481 476
= 174 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 543
all 2377
all 2378
+ 475 228
s 2380
* 2381 5
s 2382
= 1386 2383
imp 2384 89
all 2385
imp 2386 89
* 1 2383
+ 2388 1384
= 17 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 2396 89
imp 2379 2397
imp 2398 89
imp 2399 89
imp 361 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2371 2408
all 2409
imp 1412 2410
all 2411
+ 366 0
= 174 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 494
all 2418
all 2419
+ 132 117
s 2421
+ 2422 1
+ 230 0
s 2424
* 2425 5
s 2426
= 2423 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 2421
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
imp 2440 89
imp 2420 2441
imp 2442 89
imp 2443 89
imp 361 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 1990 2452
all 2453
ind 1412
+ 481 0
= 174 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 543
all 2461
all 2462
+ 475 0
s 2464
* 2465 5
s 2466
= 1386 2467
imp 2468 89
all 2469
imp 2470 89
* 1 2467
+ 2472 1384
= 17 2473
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 2471 2478
imp 2479 89
imp 2480 89
imp 2463 2481
imp 2482 89
imp 2483 89
imp 361 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 1979 647
imp 2493 89
imp 2494 89
imp 361 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 365 543
all 2504
all 2505
imp 2506 647
imp 2507 89
imp 2508 89
imp 361 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2506 432
imp 2518 89
imp 2519 89
imp 361 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
= 0 1
imp 2528 2529
imp 2517 2530
imp 365 1157
all 2532
all 2533
= 229 348
imp 2535 89
all 2536
imp 2537 89
+ 353 132
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
imp 2546 89
imp 2534 2547
imp 2548 89
imp 2549 89
imp 361 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2534 432
imp 2559 89
imp 2560 89
imp 361 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 109
imp 2558 2570
all 2571
imp 1675 613
imp 2573 89
imp 2574 89
imp 361 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 1686 109
imp 2583 2584
all 2585
all 2586
spec 629 17 1723
spec 2587 0 2588
spec 2572 0 2589
spec 2531 1 2590
spec 658 17 1723
mp 2503 2591 2592
mp 1990 2593 1723
+ 2425 1
= 2595 1944
imp 2596 89
all 2597
imp 2598 89
+ 1949 2424
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 2002 2608
imp 2609 89
imp 2610 89
imp 361 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
+ 17 0
+ 117 0
= 1 2621
add0 17
law 2623
refl 2620
law 2625
subst 2622 2620 17 2624 2626
= 1 2620
add0 5
law 2629
refl 2078
law 2631
subst 2628 2078 5 2630 2632
subst 1808 5 2078 2633 1723
subst 2619 17 2620 2627 2634
subst 2492 0 1 2594 2635
intro 2636
gen 2637
mp 2454 2455 2638
imp 1252 89
all 2640
imp 2300 89
all 2642
imp 2643 89
spec 1088 117 1723
spec 2644 5 2645
+ 530 1090
= 174 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 1157
all 2652
all 2653
+ 1162 1
+ 366 231
s 2656
* 2657 5
s 2658
= 2655 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 1161
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2654 2673
imp 2674 89
imp 2675 89
imp 361 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
+ 530 366
= 174 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 1157
all 2690
all 2691
+ 366 230
s 2693
* 2694 5
s 2695
= 2255 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 2253
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2709 89
imp 2692 2710
imp 2711 89
imp 2712 89
imp 361 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 634 582
all 2722
imp 2723 89
s 481
+ 1144 2725
= 174 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 1672
all 2731
all 2732
+ 366 117
s 2734
+ 2735 1
s 2372
* 2737 5
s 2738
= 2736 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 2734
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
imp 2752 89
imp 2733 2753
imp 2754 89
imp 2755 89
imp 361 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
= 1 17
imp 2723 199
imp 2724 109
imp 2767 89
imp 2766 2768
imp 1094 1157
all 2770
all 2771
= 229 1100
imp 2773 89
all 2774
imp 2775 89
+ 1105 132
= 17 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2776 2782
imp 2783 89
imp 2784 89
imp 2772 2785
imp 2786 89
imp 2787 89
imp 361 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 1208 1672
all 2797
all 2798
imp 2799 1227
imp 2800 89
imp 2801 89
imp 361 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
= 174 2725
imp 2811 89
all 2812
imp 2813 89
imp 2814 1672
all 2815
all 2816
s 476
* 2818 5
s 2819
= 419 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 117
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
imp 2833 89
imp 2817 2834
imp 2835 89
imp 2836 89
imp 361 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 577 375
imp 370 2846
all 2847
imp 2848 1126
imp 2848 89
imp 2850 1128
imp 2851 89
imp 2849 2852
imp 2853 89
imp 2845 2854
imp 2810 2855
= 174 530
imp 2857 89
all 2858
imp 2859 89
= 59 1691
imp 2861 89
all 2862
imp 2863 89
imp 2864 376
all 2865
imp 2866 396
imp 2866 89
imp 2868 410
imp 2869 89
imp 2867 2870
imp 2871 89
imp 297 2872
imp 2860 2873
all 2874
all 2875
* 1090 5
s 2877
= 229 2878
imp 2879 89
all 2880
imp 2881 89
* 1 2878
+ 2883 132
= 17 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 2882 2889
imp 2890 89
imp 2891 89
imp 2876 2892
imp 2893 89
imp 2894 89
imp 361 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
s 530
= 174 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 2873
all 2909
all 2910
s 1090
* 2912 5
s 2913
= 419 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 117
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 2927 89
imp 2911 2928
imp 2929 89
imp 2930 89
imp 361 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 634 375
imp 485 2940
all 2941
imp 2942 1126
imp 2942 89
imp 2944 1128
imp 2945 89
imp 2943 2946
imp 2947 89
imp 2939 2948
imp 2903 2949
all 2950
v n13
= 59 2952
imp 2953 89
all 2954
imp 2955 89
imp 2956 376
all 2957
imp 2958 396
imp 2958 89
imp 2960 410
imp 2961 89
imp 2959 2962
imp 2963 89
imp 297 2964
imp 529 2965
all 2966
all 2967
imp 2968 613
imp 2969 89
imp 2970 89
imp 361 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 1094 2965
all 2980
all 2981
imp 2982 1114
imp 2983 89
imp 2984 89
imp 361 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 534 582
all 2994
imp 2995 1126
imp 2995 89
imp 2997 1128
imp 2998 89
imp 2996 2999
imp 3000 89
imp 2993 3001
imp 2979 3002
all 3003
all 3004
spec 1137 132 1723
spec 3005 17 3006
spec 2951 1 3007
spec 2856 5 3008
mp 1252 3009 1723
mp 2796 3010 1723
mp 2767 1723 1723
intro 3012
intro 3013
mp 2769 3011 3014
intro 3015
dne 3016
mp 2724 3017 1723
refl 5
law 3019
subst 2765 5 1 3018 3020
imp 863 1672
all 3022
all 3023
+ 2257 1
= 3025 1944
imp 3026 89
all 3027
imp 3028 89
+ 1949 2256
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3029 3035
imp 3036 89
imp 3037 89
imp 3024 3038
imp 3039 89
imp 3040 89
imp 361 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
s 138
+ 132 173
= 1385 1
+ 17 132
+ 51 3053
+ 230 251
= 1 3055
= 3055 1
+ 51 17
+ 132 3058
+ 51 117
+ 230 3060
= 3061 1
+ 51 138
+ 51 1384
= 3064 346
+ 230 1
+ 1 230
= 3066 3067
spec 15 132 1723
spec 3068 17 3069
refl 3063
law 3071
subst 3065 138 3053 3070 3072
+ 230 346
+ 51 3066
= 3074 3075
+ 475 8
+ 475 1
+ 5 3078
= 3077 3079
all 3080
spec 34 132 1723
spec 3081 51 3082
spec 3076 17 3083
subst 3062 3063 3054 3073 3084
= 3055 3066
= 251 1
+ 17 51
spec 2045 51 2046
+ 117 51
= 1 3090
= 3090 1
s 2620
s 2621
= 3094 198
refl 3093
law 3096
subst 3095 2620 17 2624 3097
addS 17 0
law 3099
subst 3092 3093 173 3098 3100
refl 3088
law 3102
subst 3091 3088 173 3101 3103
subst 3087 3088 3058 3089 3104
refl 3051
law 3106
subst 3086 173 3058 3105 3107
subst 3057 3059 3054 3085 3108
subst 3056 3051 3054 3109 3107
+ 3053 51
+ 117 230
+ 3112 51
= 3113 1
+ 51 132
+ 17 3115
+ 117 346
+ 51 118
= 3117 3118
+ 132 8
+ 5 133
= 3120 3121
all 3122
spec 34 17 1723
spec 3123 51 3124
spec 3119 132 3125
+ 132 51
+ 17 3127
+ 230 51
+ 117 3129
= 3130 118
spec 3068 51 3069
refl 3128
law 3133
subst 3131 3127 3115 3132 3134
+ 3112 1
+ 117 3066
= 3136 3137
+ 132 5
+ 3139 1
= 3140 3120
all 3141
spec 23 17 1723
spec 3142 132 3143
spec 3138 51 3144
subst 3114 3128 3116 3135 3145
subst 3114 3116 3054 3126 3146
s 3053
= 1 3113
+ 3053 0
s 3150
+ 3112 0
s 3152
= 3153 198
add0 3053
law 3155
refl 3151
law 3157
subst 3154 3150 3053 3156 3158
addS 3053 0
law 3160
subst 3114 3151 3148 3159 3161
refl 3111
law 3163
subst 3149 3111 3148 3162 3164
= 1385 198
refl 3050
law 3167
subst 3166 138 3053 3070 3168
subst 3052 3148 3111 3165 3169
subst 3052 3111 3054 3147 3170
subst 3052 3054 3051 3110 3171
+ 1144 481
s 3173
= 174 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 1672
all 3179
all 3180
s 1139
s 3182
* 3183 5
s 3184
= 419 3185
imp 3186 89
all 3187
imp 3188 89
* 1 3185
+ 3190 117
= 17 3191
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
imp 3189 3196
imp 3197 89
imp 3198 89
imp 3181 3199
imp 3200 89
imp 3201 89
imp 361 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
refl 118
law 3211
= 59 1161
imp 3213 89
all 3214
imp 3215 89
imp 3216 375
imp 634 3217
all 3218
imp 3219 89
= 174 3173
imp 3221 89
all 3222
imp 3223 89
imp 3224 1672
all 3225
all 3226
* 3182 5
s 3228
= 419 3229
imp 3230 89
all 3231
imp 3232 89
* 1 3229
+ 3234 117
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
imp 3242 89
imp 3227 3243
imp 3244 89
imp 3245 89
imp 361 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 59 2693
imp 3255 89
all 3256
imp 3257 89
imp 3258 375
imp 370 3259
all 3260
imp 3261 89
imp 3262 3210
imp 3254 3263
imp 958 2873
all 3265
all 3266
imp 3267 1034
imp 3268 89
imp 3269 89
imp 361 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 480 2873
all 3279
all 3280
imp 3281 514
imp 3282 89
imp 3283 89
imp 361 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 489 3292
imp 3278 3293
all 3294
spec 1052 132 1723
spec 3295 138 3296
spec 3264 118 3297
mp 2721 3298 1723
imp 3219 2723
imp 2723 3219
imp 3301 89
imp 3300 3302
+ 366 17
= 59 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 375
imp 370 3309
all 3310
imp 370 1274
all 3312
imp 3311 3313
imp 3313 3311
imp 3315 89
imp 3314 3316
imp 3317 89
spec 1351 132 1723
spec 3318 17 3319
mp 3300 1723 1723
intro 3321
intro 3322
mp 3303 3320 3323
intro 3324
dne 3325
mp 3219 3326 1723
mp 2723 1723 3327
intro 3328
mp 3220 3299 3329
subst 3210 118 118 3212 3330
subst 3049 3050 3051 3172 3331
subst 2764 1 5 3021 3332
mp 2684 1723 3333
intro 3334
mp 2766 1723 1723
intro 3336
intro 3337
mp 2769 3011 3338
intro 3339
dne 3340
mp 2723 3341 1723
subst 2765 5 198 3342 3020
+ 366 228
s 3344
+ 3345 1
= 3346 1944
imp 3347 89
all 3348
imp 3349 89
+ 1949 3344
= 17 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
imp 3350 3356
imp 3357 89
imp 3358 89
imp 3024 3359
imp 3360 89
imp 3361 89
imp 361 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
s 118
+ 117 198
s 3139
= 3373 1
+ 51 2044
+ 132 6
= 1 3376
= 3376 1
+ 132 2041
= 3379 1
+ 51 3139
= 3381 346
+ 1 132
= 133 3383
spec 15 117 1723
spec 3384 1 3385
refl 3118
law 3387
subst 3382 118 2044 3386 3388
+ 132 346
+ 51 133
= 3390 3391
+ 230 8
+ 5 3066
= 3393 3394
all 3395
spec 34 117 1723
spec 3396 51 3397
spec 3392 1 3398
subst 3380 3118 3375 3389 3399
= 3376 133
refl 3372
law 3402
subst 3401 198 346 2092 3403
subst 3378 3117 3375 3400 3404
subst 3377 3372 3375 3405 3403
+ 2044 51
+ 5 132
+ 3408 51
= 3409 1
+ 1 3060
+ 5 346
+ 51 8
= 3412 3413
spec 34 1 1723
spec 33 51 3415
spec 3414 117 3416
+ 1 3090
+ 5 3127
= 3419 8
spec 3384 51 3385
refl 3418
law 3422
subst 3420 3090 3060 3421 3423
+ 3408 1
= 3425 3121
spec 23 1 1723
spec 22 117 3427
spec 3426 51 3428
subst 3410 3418 3411 3424 3429
subst 3410 3411 3375 3417 3430
s 2044
= 1 3409
+ 2044 0
s 3434
+ 3408 0
s 3436
= 3437 198
add0 2044
law 3439
refl 3435
law 3441
subst 3438 3434 2044 3440 3442
addS 2044 0
law 3444
subst 3410 3435 3432 3443 3445
refl 3407
law 3447
subst 3433 3407 3432 3446 3448
= 3373 198
refl 3371
law 3451
subst 3450 118 2044 3386 3452
subst 3374 3432 3407 3449 3453
subst 3374 3407 3375 3431 3454
subst 3374 3375 3372 3406 3455
= 1055 3185
imp 3457 89
all 3458
imp 3459 89
+ 3190 251
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3460 3466
imp 3467 89
imp 3468 89
imp 3181 3469
imp 3470 89
imp 3471 89
imp 361 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3261 3480
imp 3254 3481
imp 3281 1068
imp 3483 89
imp 3484 89
imp 361 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 487 3493
imp 3278 3494
all 3495
spec 1083 132 1723
spec 3496 138 3497
spec 3482 118 3498
mp 2721 3499 1723
mp 3301 1723 1723
intro 3501
intro 3502
mp 3303 3320 3503
intro 3504
dne 3505
mp 2723 3506 1723
mp 3219 3500 3507
subst 3210 3371 3372 3456 3508
subst 3370 3050 3051 3172 3509
subst 2764 198 5 3343 3510
mp 2684 1723 3511
intro 3512
mp 2724 3335 3513
intro 3514
dne 3515
intro 3516
imp 2799 1797
imp 3518 89
imp 3519 89
imp 361 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
= 2736 3229
imp 3529 89
all 3530
imp 3531 89
+ 3234 2734
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3540 89
imp 3227 3541
imp 3542 89
imp 3543 89
imp 361 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3528 3552
spec 3553 1 1723
mp 1252 3554 1723
mp 2721 3517 3555
mp 2684 1723 3556
intro 3557
gen 3558
mp 2641 2646 3559
intro 3560
dne 3561
intro 3562
gen 3563
intro 3564
gen 3565
mp 2412 2639 3566
intro 3567
gen 3568
gen 3569
mp 1416 2357 3570
intro 3571
= 59 2421
imp 3573 89
all 3574
imp 3575 89
imp 3576 375
imp 581 3577
spec 3578 1 1723
mp 374 3579 1723
= 70 132
imp 3581 89
all 3582
imp 3583 89
= 70 3139
imp 3585 89
all 3586
imp 3587 89
imp 1264 3588
imp 3584 3589
spec 1326 1 1723
spec 1325 17 3591
spec 3590 5 3592
mp 374 3593 1723
mp 706 3594 1723
mp 1342 3580 3595
intro 3596
intro 3597
gen 3598
intro 3599
mp 1346 1723 3600
spec 1046 1 1723
mp 374 3602 1723
imp 3588 1264
imp 3584 3604
spec 1337 1 1723
spec 1336 17 3606
spec 3605 5 3607
mp 374 3608 1723
mp 1342 3609 1723
mp 706 3603 3610
intro 3611
intro 3612
gen 3613
intro 3614
mp 1347 3601 3615
intro 3616
gen 3617
gen 3618
mp 1352 3572 3619
intro 3620
* 132 1
= 3622 17
imp 3623 89
all 3624
imp 3625 89
= 3622 1190
imp 3627 89
all 3628
* 230 1
= 3630 117
imp 3631 89
all 3632
imp 3633 89
+ 2421 1
= 3635 132
imp 3636 89
all 3637
imp 3638 89
= 17 0
* 475 1
= 3641 5
imp 3642 89
all 3643
imp 3644 89
= 1 117
refl 17
law 3647
subst 3646 17 0 1723 3648
spec 92 132 1723
subst 3645 0 17 3649 3650
intro 3651
= 118 0
imp 3653 89
all 3654
imp 3655 89
spec 1332 17 1723
+ 117 132
+ 3658 1
+ 0 132
= 3659 3660
imp 3661 89
all 3662
imp 3663 89
+ 0 5
= 3140 3665
imp 3666 89
all 3667
imp 3668 89
= 133 0
imp 3670 89
all 3671
imp 3672 89
imp 3669 3673
+ 831 1
= 3675 18
imp 3676 89
all 3677
imp 3678 89
= 3066 17
imp 3680 89
all 3681
imp 3682 89
imp 3679 3683
all 3684
spec 171 17 1723
spec 3685 0 3686
spec 3674 117 3687
= 3635 3660
imp 3689 89
all 3690
imp 3691 89
= 3659 2421
imp 3693 89
all 3694
imp 3695 89
+ 132 230
+ 3697 1
+ 230 132
= 3698 3699
imp 3700 89
all 3701
imp 3702 89
+ 3699 1
= 3704 5
imp 3705 89
all 3706
imp 3707 89
= 3698 5
imp 3709 89
all 3710
imp 3711 89
imp 3708 3712
imp 3703 3713
+ 0 117
+ 230 475
+ 3716 1
= 3717 17
imp 3718 89
all 3719
imp 3720 89
= 3717 5
imp 3722 89
all 3723
imp 3724 89
imp 113 3725
imp 3721 3726
all 3727
+ 17 117
spec 130 3729 1723
spec 3728 1190 3730
spec 3714 3715 3731
= 3729 1190
= 3658 1
imp 3734 3712
spec 115 3729 1723
spec 3735 1190 3736
= 1 2421
spec 3384 17 3385
refl 1190
law 3740
subst 3738 1190 3729 3739 3741
mp 3733 3737 3742
mp 3696 3732 3743
= 133 3660
imp 3745 89
all 3746
imp 3747 89
= 3704 230
imp 3749 89
all 3750
imp 3751 89
= 3066 5
imp 3753 89
all 3754
imp 3755 89
imp 3756 3708
imp 3752 3757
+ 475 230
+ 3759 1
= 3760 17
imp 3761 89
all 3762
imp 3763 89
= 3760 5
imp 3765 89
all 3766
imp 3767 89
imp 113 3768
imp 3764 3769
all 3770
spec 130 1190 1723
spec 3771 117 3772
spec 3758 3715 3773
mp 3639 3774 1723
= 117 3715
= 132 1
imp 3777 3756
spec 115 117 1723
spec 3778 3715 3779
= 1 3660
spec 3 117 1723
refl 3715
law 3783
subst 3781 3715 117 3782 3784
mp 3776 3780 3785
mp 3748 3775 3786
mp 3692 3744 3787
mp 3664 3688 3788
mp 3656 3657 3789
mp 3640 3652 3790
intro 3791
* 230 5
+ 3793 1
= 3794 132
imp 3795 89
all 3796
imp 3797 89
= 3635 3793
imp 3799 89
all 3800
imp 3801 89
* 475 17
= 3704 3803
imp 3804 89
all 3805
imp 3806 89
+ 3803 1
= 3808 5
imp 3809 89
all 3810
imp 3811 89
imp 3812 3708
imp 3807 3813
spec 3771 3622 3772
spec 3814 117 3815
= 1190 3622
= 2421 1
imp 3818 3708
spec 115 1190 1723
spec 3819 3622 3820
= 1 3793
refl 3622
law 3823
subst 3822 3622 1190 1723 3824
mp 3817 3821 3825
mp 3802 3816 3826
* 230 17
+ 3828 1
= 3829 132
imp 3830 89
all 3831
imp 3832 89
= 3794 3828
imp 3834 89
all 3835
imp 3836 89
* 475 117
= 3808 3838
imp 3839 89
all 3840
imp 3841 89
+ 3838 1
= 3843 5
imp 3844 89
all 3845
imp 3846 89
imp 3847 3812
imp 3842 3848
* 366 117
+ 3850 1
= 3851 17
imp 3852 89
all 3853
imp 3854 89
= 3851 5
imp 3856 89
all 3857
imp 3858 89
imp 113 3859
imp 3855 3860
all 3861
* 132 5
spec 130 3622 1723
spec 3862 3863 3864
spec 3849 117 3865
= 3066 230
imp 3867 89
all 3868
imp 3869 89
= 3078 475
imp 3871 89
all 3872
imp 3873 89
* 475 5
= 3808 3875
imp 3876 89
all 3877
imp 3878 89
imp 113 3879
imp 3874 3880
+ 366 1
= 3882 366
imp 3883 89
all 3884
imp 3885 89
* 366 17
+ 3887 1
* 366 5
= 3888 3889
imp 3890 89
all 3891
imp 3892 89
imp 113 3893
imp 3886 3894
all 3895
+ 481 1
= 3897 117
imp 3898 89
all 3899
imp 3900 89
* 481 17
+ 3902 1
= 3903 153
imp 3904 89
all 3905
imp 3906 89
imp 113 3907
imp 3901 3908
all 3909
all 3910
spec 162 132 1723
spec 3911 132 3912
spec 3896 1 3913
spec 3881 5 3914
spec 97 132 1723
mp 3870 3915 3916
imp 710 702
spec 211 5 1723
spec 3918 1 3919
mp 205 3920 1723
mp 209 3917 3921
mp 3837 3866 3922
= 3863 117
= 3828 1
imp 3925 3847
spec 115 3863 1723
spec 3926 117 3927
mp 3924 3928 1723
mp 3833 3923 3929
mp 3798 3827 3930
mp 3639 3792 3931
mp 3634 1723 3932
intro 3933
= 3641 132
imp 3935 89
all 3936
imp 3937 89
spec 3936 1 1723
+ 132 3630
= 3940 2421
+ 1 3875
= 3942 3383
= 3875 132
imp 3943 3944
+ 1 3887
= 3946 13
= 3887 5
imp 3947 3948
all 3949
spec 46 3630 1723
spec 3950 117 3951
spec 3945 132 3952
+ 230 3875
= 3954 1
+ 3828 3630
+ 3838 3875
= 3957 1
* 230 25
* 475 140
= 3960 1
= 3960 3641
refl 3959
law 3963
subst 3962 25 5 1723 3964
subst 3961 3793 2421 1723 3965
= 1 3960
* 475 118
+ 3838 3641
= 3968 3969
* 366 8
* 366 1
+ 3889 3972
= 3971 3973
all 3974
spec 74 230 1723
spec 3975 17 3976
spec 3970 1 3977
subst 3967 3959 3956 3978 3964
subst 3958 3959 2421 3966 3979
= 3954 3942
= 1 3838
refl 3828
law 3983
subst 3982 3828 132 1723 3984
refl 3940
law 3986
subst 3981 132 3828 3985 3987
subst 3955 3956 2421 3980 3988
mp 3941 3953 3989
mp 3631 3939 3990
intro 3991
mp 3938 1723 3992
intro 3993
gen 3994
mp 112 1723 3995
intro 3996
dne 3997
mp 3634 1723 3998
intro 3999
mp 205 3934 4000
intro 4001
dne 4002
mp 3634 1723 4003
intro 4004
gen 4005
mp 3629 1723 4006
intro 4007
dne 4008
mp 3626 1723 4009
intro 4010
gen 4011
mp 679 1723 4012
intro 4013
dne 4014
intro 4015
intro 4016
gen 4017
gen 4018
gen 4019
mp 1338 3621 4020
intro 4021
spec 219 1 1723
spec 218 0 4023
mp 1331 4024 1723
spec 102 1 1723
mp 102 4025 4026
intro 4027
gen 4028
mp 1333 4022 4029
intro 4030
imp 3629 89
= 3630 2421
imp 4033 89
all 4034
imp 4035 89
* 132 8
= 4037 1190
spec 4034 8 1723
* 230 18
= 4040 1
+ 3863 3622
+ 3828 3793
= 4043 1
+ 117 3622
+ 132 3793
= 4046 133
refl 4045
law 4048
subst 4047 3622 17 1723 4049
+ 1 3793
= 4043 4051
refl 4042
law 4053
subst 4052 3863 117 1723 4054
subst 4044 4045 1190 4050 4055
= 3959 3956
* 475 8
+ 3875 3641
= 4058 4059
all 4060
spec 74 132 1723
spec 4061 5 4062
spec 4057 1 4063
subst 4041 4042 1190 4056 4064
mp 4038 4039 4065
intro 4066
mp 4036 1723 4067
intro 4068
gen 4069
mp 3625 1723 4070
intro 4071
dne 4072
mp 4032 1723 4073
intro 4074
gen 4075
mp 679 1723 4076
intro 4077
dne 4078
intro 4079
intro 4080
gen 4081
gen 4082
gen 4083
mp 1327 4031 4084
intro 4085
imp 480 1297
all 4087
all 4088
imp 4089 514
imp 4090 89
imp 4091 89
imp 361 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 1125 113
all 4101
imp 4100 4102
all 4103
imp 1315 4104
all 4105
= 59 1461
imp 4107 89
all 4108
imp 4109 89
imp 4110 376
all 4111
imp 4112 396
imp 4112 89
imp 4114 410
imp 4115 89
imp 4113 4116
imp 4117 89
imp 297 4118
imp 365 4119
all 4120
all 4121
imp 4122 432
imp 4123 89
imp 4124 89
imp 361 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 1990 113
all 4134
imp 4133 4135
all 4136
ind 1315
imp 2528 113
all 4139
imp 4122 647
imp 4141 89
imp 4142 89
imp 361 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 365 1297
all 4152
all 4153
imp 4154 647
imp 4155 89
imp 4156 89
imp 361 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4154 432
imp 4166 89
imp 4167 89
imp 361 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 4176 2529
imp 4165 4177
imp 365 1578
all 4179
all 4180
imp 4181 2547
imp 4182 89
imp 4183 89
imp 361 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4181 432
imp 4193 89
imp 4194 89
imp 361 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 109
imp 4192 4204
all 4205
imp 529 1645
all 4207
all 4208
imp 4209 613
imp 4210 89
imp 4211 89
imp 361 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4209 562
imp 4221 89
imp 4222 89
imp 361 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 109
imp 4220 4232
all 4233
all 4234
spec 629 69 1723
spec 4235 0 4236
spec 4206 0 4237
spec 4178 1 4238
spec 658 69 1723
mp 4151 4239 4240
mp 4133 4241 1723
intro 4026
gen 4243
subst 4140 0 1 4242 4244
intro 4245
gen 4246
mp 4137 4138 4247
imp 529 1578
all 4249
all 4250
imp 4251 562
imp 4252 89
imp 4253 89
imp 361 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 1659 89
all 4265
imp 4266 89
spec 1088 732 1723
spec 4267 5 4268
imp 2814 1157
all 4270
all 4271
imp 4272 2834
imp 4273 89
imp 4274 89
imp 361 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 126
all 4284
imp 1211 1797
imp 4286 89
imp 4287 89
imp 361 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 113
all 4297
= 59 1472
imp 4299 89
all 4300
imp 4301 89
imp 4302 582
all 4303
imp 4304 89
imp 2908 1672
all 4306
all 4307
imp 4308 2928
imp 4309 89
imp 4310 89
imp 361 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 113
all 4320
imp 4304 199
imp 4305 109
imp 4323 89
imp 4322 4324
imp 1094 1578
all 4326
all 4327
imp 4328 2785
imp 4329 89
imp 4330 89
imp 361 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 1208 1645
all 4340
all 4341
imp 4342 1227
imp 4343 89
imp 4344 89
imp 361 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 2814 1645
all 4354
all 4355
imp 4356 2834
imp 4357 89
imp 4358 89
imp 361 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
= 59 1508
imp 4368 89
all 4369
imp 4370 89
imp 4371 2846
all 4372
imp 4373 1126
imp 4373 89
imp 4375 1128
imp 4376 89
imp 4374 4377
imp 4378 89
imp 4367 4379
imp 4353 4380
* 1691 1631
= 59 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 376
all 4387
imp 4388 396
imp 4388 89
imp 4390 410
imp 4391 89
imp 4389 4392
imp 4393 89
imp 297 4394
imp 2860 4395
all 4396
all 4397
imp 4398 2892
imp 4399 89
imp 4400 89
imp 361 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 2908 4395
all 4410
all 4411
imp 4412 2928
imp 4413 89
imp 4414 89
imp 361 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4110 2940
all 4424
imp 4425 1126
imp 4425 89
imp 4427 1128
imp 4428 89
imp 4426 4429
imp 4430 89
imp 4423 4431
imp 4409 4432
all 4433
* 2952 1691
= 59 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 376
all 4440
imp 4441 396
imp 4441 89
imp 4443 410
imp 4444 89
imp 4442 4445
imp 4446 89
imp 297 4447
imp 529 4448
all 4449
all 4450
imp 4451 613
imp 4452 89
imp 4453 89
imp 361 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 1094 4448
all 4463
all 4464
imp 4465 1114
imp 4466 89
imp 4467 89
imp 361 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 1288 582
all 4477
imp 4478 1126
imp 4478 89
imp 4480 1128
imp 4481 89
imp 4479 4482
imp 4483 89
imp 4476 4484
imp 4462 4485
all 4486
all 4487
* 132 117
spec 1137 4489 1723
spec 4488 17 4490
spec 4434 1 4491
spec 4381 5 4492
mp 4262 4493 1723
mp 4339 4494 1723
mp 4323 1723 1723
intro 4496
intro 4497
mp 4325 4495 4498
intro 4499
dne 4500
mp 4305 4501 1723
subst 2765 5 1 4502 3020
imp 2860 1672
all 4504
all 4505
= 419 2878
imp 4507 89
all 4508
imp 4509 89
+ 2883 117
= 17 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4510 4516
imp 4517 89
imp 4518 89
imp 4506 4519
imp 4520 89
imp 4521 89
imp 361 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 3278 89
all 4533
imp 4534 89
spec 1088 132 1723
spec 4535 117 4536
= 133 17
imp 4538 89
all 4539
imp 4540 89
imp 113 911
imp 4541 4542
imp 113 3756
imp 3683 4544
all 4545
spec 130 17 1723
spec 4546 1 4547
spec 4543 5 4548
= 174 1144
imp 4550 89
all 4551
imp 4552 89
imp 4553 2873
all 4554
all 4555
* 2725 5
s 4557
= 419 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 117
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
imp 4571 89
imp 4556 4572
imp 4573 89
imp 4574 89
imp 361 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 911
spec 4584 1 1723
mp 4530 4585 1723
mp 126 4549 4586
= 229 2914
imp 4588 89
all 4589
imp 4590 89
+ 2919 132
= 17 4592
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
imp 4591 4597
imp 4598 89
imp 4599 89
imp 4308 4600
imp 4601 89
imp 4602 89
imp 361 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
= 3066 231
imp 4612 89
all 4613
imp 4614 89
= 3078 476
imp 4616 89
all 4617
imp 4618 89
= 229 4558
imp 4620 89
all 4621
imp 4622 89
+ 4563 132
= 17 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4623 4629
imp 4630 89
imp 4631 89
imp 4556 4632
imp 4633 89
imp 4634 89
imp 361 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
s 1144
= 174 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 2873
all 4649
all 4650
s 2725
* 4652 5
s 4653
= 419 4654
imp 4655 89
all 4656
imp 4657 89
* 1 4654
+ 4659 117
= 17 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4658 4665
imp 4666 89
imp 4667 89
imp 4651 4668
imp 4669 89
imp 4670 89
imp 361 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 113
imp 4643 4680
imp 4619 4681
= 3882 1090
imp 4683 89
all 4684
imp 4685 89
= 174 1631
imp 4687 89
all 4688
imp 4689 89
imp 4690 2965
all 4691
all 4692
* 2904 5
s 4694
= 229 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 132
= 17 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
imp 4708 89
imp 4693 4709
imp 4710 89
imp 4711 89
imp 361 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
s 1631
= 174 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 2965
all 4726
all 4727
s 2904
* 4729 5
s 4730
= 419 4731
imp 4732 89
all 4733
imp 4734 89
* 1 4731
+ 4736 117
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4735 4742
imp 4743 89
imp 4744 89
imp 4728 4745
imp 4746 89
imp 4747 89
imp 361 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 113
imp 4720 4757
imp 4686 4758
all 4759
= 174 1691
imp 4761 89
all 4762
imp 4763 89
v n14
= 59 4765
imp 4766 89
all 4767
imp 4768 89
imp 4769 376
all 4770
imp 4771 396
imp 4771 89
imp 4773 410
imp 4774 89
imp 4772 4775
imp 4776 89
imp 297 4777
imp 4764 4778
all 4779
all 4780
* 4644 5
s 4782
= 229 4783
imp 4784 89
all 4785
imp 4786 89
* 1 4783
+ 4788 132
= 17 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
imp 4796 89
imp 4781 4797
imp 4798 89
imp 4799 89
imp 361 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 529 4778
all 4809
all 4810
imp 4811 562
imp 4812 89
imp 4813 89
imp 361 4814
imp 4815 89
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 113
imp 4808 4823
imp 3901 4824
all 4825
all 4826
v n15
= 59 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 376
all 4833
imp 4834 396
imp 4834 89
imp 4836 410
imp 4837 89
imp 4835 4838
imp 4839 89
imp 297 4840
imp 1208 4841
all 4842
all 4843
imp 4844 1227
imp 4845 89
imp 4846 89
imp 361 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 529 4841
all 4856
all 4857
imp 4858 562
imp 4859 89
imp 4860 89
imp 361 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 113
imp 4855 4870
imp 137 4871
all 4872
all 4873
all 4874
spec 1259 230 1723
spec 4875 132 4876
spec 4827 228 4877
spec 4760 1 4878
spec 4682 5 4879
spec 107 132 1723
mp 4615 4880 4881
mp 4530 4882 1723
mp 4611 4883 1723
mp 209 4587 4884
mp 122 1723 4885
intro 4886
gen 4887
mp 4532 4537 4888
intro 4889
dne 4890
intro 4891
gen 4892
subst 4321 1 5 4503 4893
mp 4285 1723 4894
intro 4895
mp 4322 1723 1723
intro 4897
intro 4898
mp 4325 4495 4899
intro 4900
dne 4901
mp 4304 4902 1723
subst 2765 5 198 4903 3020
= 419 17
imp 4905 89
all 4906
imp 4907 89
= 229 5
imp 4909 89
all 4910
imp 4911 89
imp 370 2940
all 4913
imp 4914 199
imp 4914 89
imp 4916 109
imp 4917 89
imp 4915 4918
imp 370 375
imp 485 4920
all 4921
imp 4922 1126
imp 4922 89
imp 4924 1128
imp 4925 89
imp 4923 4926
imp 4927 89
imp 4679 4928
imp 4643 4929
imp 485 375
imp 534 4931
all 4932
imp 4933 1126
imp 4933 89
imp 4935 1128
imp 4936 89
imp 4934 4937
imp 4938 89
imp 4756 4939
imp 4720 4940
all 4941
imp 4811 613
imp 4943 89
imp 4944 89
imp 361 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
imp 1094 4778
all 4954
all 4955
imp 4956 1114
imp 4957 89
imp 4958 89
imp 361 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 1148 582
all 4968
imp 4969 1126
imp 4969 89
imp 4971 1128
imp 4972 89
imp 4970 4973
imp 4974 89
imp 4967 4975
imp 4953 4976
all 4977
all 4978
spec 1137 230 1723
spec 4979 132 4980
spec 4942 1 4981
spec 4930 5 4982
mp 4530 4983 1723
mp 4611 4984 1723
mp 4915 1723 1723
intro 4986
intro 4987
mp 4919 4985 4988
intro 4989
dne 4990
= 3641 1508
imp 4992 89
all 4993
imp 4994 89
= 3972 1461
imp 4996 89
all 4997
imp 4998 89
imp 1288 1274
all 5000
imp 485 1274
all 5002
imp 5001 5003
imp 4999 5004
* 481 1
= 5006 17
imp 5007 89
all 5008
imp 5009 89
imp 534 1274
all 5011
imp 1276 5012
imp 5010 5013
all 5014
spec 1282 230 1723
spec 5015 1472 5016
spec 5005 132 5017
* 230 475
= 5019 1472
spec 4993 475 1723
= 1 1508
* 1 366
= 3972 5023
spec 66 475 1723
spec 5024 230 5025
refl 1472
law 5027
subst 5022 1472 5019 5026 5028
mp 5020 5021 5029
intro 5030
mp 4995 5018 5031
mp 4425 5032 1723
mp 4914 4991 5033
subst 2765 5 198 5034 3020
= 229 6
imp 5036 89
all 5037
imp 5038 89
imp 911 5039
spec 180 17 1723
spec 5040 1 5041
mp 126 5042 4586
subst 4912 198 5 5035 5043
mp 4908 1723 5044
intro 5045
gen 5046
mp 4532 4537 5047
intro 5048
dne 5049
intro 5050
gen 5051
subst 4321 198 5 4904 5052
mp 4285 1723 5053
intro 5054
mp 4305 4896 5055
intro 5056
dne 5057
intro 5058
imp 4342 1797
imp 5060 89
imp 5061 89
imp 361 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 4530 113
all 5071
imp 5070 5072
spec 5073 1 1723
mp 4262 5074 1723
mp 4298 5059 5075
mp 4285 1723 5076
intro 5077
gen 5078
mp 4264 4269 5079
intro 5080
dne 5081
intro 5082
gen 5083
intro 5084
gen 5085
mp 4106 4248 5086
gen 5087
gen 5088
mp 1318 4086 5089
intro 5090
= 3622 117
imp 5092 89
all 5093
imp 5094 89
= 70 230
imp 5096 89
all 5097
imp 5098 89
= 3630 5
imp 5100 89
all 5101
imp 5102 89
imp 5103 1264
imp 5099 5104
spec 1272 1 1723
spec 1271 117 5106
spec 5105 17 5107
mp 581 5108 1723
mp 5095 5109 1723
mp 374 3602 5110
mp 706 5111 1723
intro 5112
intro 5113
gen 5114
intro 5115
intro 5116
gen 5117
gen 5118
gen 5119
mp 1283 5091 5120
intro 5121
* 132 59
= 5123 17
spec 3632 59 1723
* 230 69
= 5126 1
* 3863 1
* 3828 5
= 5129 1
= 5129 64
refl 5128
law 5132
subst 5131 3863 117 1723 5133
subst 5130 676 17 1723 5134
= 1 5129
* 3828 1
* 230 70
= 5137 5138
* 3875 1
* 475 59
= 5140 5141
all 5142
spec 86 132 1723
spec 5143 5 5144
spec 5139 1 5145
subst 5136 5128 5123 5146 5133
subst 5127 5128 17 5135 5147
mp 5124 5125 5148
intro 5149
mp 3634 1723 5150
intro 5151
gen 5152
mp 679 1723 5153
intro 5154
dne 5155
mp 3626 1723 5156
intro 5157
gen 5158
mp 679 1723 5159
intro 5160
dne 5161
intro 5162
intro 5163
gen 5164
gen 5165
gen 5166
mp 1273 5122 5167
intro 5168
= 25 140
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 122 5174
+ 530 230
= 174 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 1672
all 5181
all 5182
* 2735 5
s 5184
= 229 5185
imp 5186 89
all 5187
imp 5188 89
* 1 5185
+ 5190 132
= 17 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5189 5196
imp 5197 89
imp 5198 89
imp 5183 5199
imp 5200 89
imp 5201 89
imp 361 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 2305 2873
all 5211
all 5212
= 419 2312
imp 5214 89
all 5215
imp 5216 89
+ 2317 117
= 17 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5217 5223
imp 5224 89
imp 5225 89
imp 5213 5226
imp 5227 89
imp 5228 89
imp 361 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
= 8 138
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 911 5242
imp 5243 89
imp 5237 5244
+ 1631 475
= 174 5246
imp 5247 89
all 5248
imp 5249 89
imp 5250 2965
all 5251
all 5252
+ 530 132
s 5254
* 5255 5
s 5256
= 419 5257
imp 5258 89
all 5259
imp 5260 89
* 1 5257
+ 5262 117
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5261 5268
imp 5269 89
imp 5270 89
imp 5253 5271
imp 5272 89
imp 5273 89
imp 361 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
+ 230 17
= 8 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 3756 5288
imp 5289 89
imp 5282 5290
all 5291
+ 231 1
= 5293 2878
imp 5294 89
all 5295
imp 5296 89
+ 2883 230
= 17 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 89
imp 4506 5306
imp 5307 89
imp 5308 89
imp 361 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
+ 1691 475
= 174 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 4778
all 5323
all 5324
+ 1144 132
s 5326
* 5327 5
s 5328
= 419 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 117
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
imp 5342 89
imp 5325 5343
imp 5344 89
imp 5345 89
imp 361 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 1197
all 5355
all 5356
imp 4583 5357
imp 958 2965
all 5359
all 5360
imp 5361 1034
imp 5362 89
imp 5363 89
imp 361 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 1143 4841
all 5373
all 5374
imp 5375 1178
imp 5376 89
imp 5377 89
imp 361 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 1197
all 5387
all 5388
imp 5372 5389
all 5390
spec 1203 230 1723
spec 5391 132 5392
spec 5358 17 5393
mp 5317 5394 1723
spec 5292 1 5395
spec 5245 5 5396
imp 863 2873
all 5398
all 5399
= 5293 1944
imp 5401 89
all 5402
imp 5403 89
+ 1949 230
= 17 5405
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 5404 5410
imp 5411 89
imp 5412 89
imp 5400 5413
imp 5414 89
imp 5415 89
imp 361 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
= 1 831
refl 133
law 5426
subst 5425 133 117 1723 5427
subst 5424 117 133 5428 1723
mp 5210 5397 5429
mp 122 1723 1723
intro 5431
intro 5432
mp 5175 5430 5433
intro 5434
dne 5435
mp 122 1723 5436
intro 5437
gen 5438
mp 136 1723 5439
intro 5440
dne 5441
intro 5442
intro 5443
intro 5444
gen 5445
gen 5446
gen 5447
gen 5448
gen 5449
mp 1260 5169 5450
intro 5451
imp 2376 1157
all 5453
all 5454
= 419 2383
imp 5456 89
all 5457
imp 5458 89
+ 2388 117
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 5455 5468
imp 5469 89
imp 5470 89
imp 361 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
+ 117 173
= 8 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 126 5485
imp 5486 89
imp 5479 5487
all 5488
imp 1199 5489
all 5490
imp 2417 543
all 5492
all 5493
= 419 2427
imp 5495 89
all 5496
imp 5497 89
+ 2432 117
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 5494 5507
imp 5508 89
imp 5509 89
imp 361 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
= 8 2620
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 113 5523
imp 5524 89
imp 5518 5525
all 5526
ind 1199
= 17 1
imp 5529 126
spec 115 5 1723
spec 5530 1 5531
= 5293 1213
imp 5533 89
all 5534
imp 5535 89
+ 1218 230
= 17 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5536 5542
imp 5543 89
imp 5544 89
imp 1211 5545
imp 5546 89
imp 5547 89
imp 361 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 4296 5529
imp 5556 5557
imp 4506 2892
imp 5559 89
imp 5560 89
imp 361 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 4530 109
imp 5569 5570
all 5571
imp 529 2873
all 5573
all 5574
imp 5575 613
imp 5576 89
imp 5577 89
imp 361 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5575 562
imp 5587 89
imp 5588 89
imp 361 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 109
imp 5586 5598
all 5599
all 5600
spec 629 117 1723
spec 5601 17 5602
spec 5572 5 5603
spec 5558 1 5604
mp 624 5605 1723
imp 863 1157
all 5607
all 5608
= 229 1944
imp 5610 89
all 5611
imp 5612 89
+ 1949 132
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5613 5619
imp 5620 89
imp 5621 89
imp 5609 5622
imp 5623 89
imp 5624 89
imp 361 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
subst 5633 2620 17 2624 1723
mp 573 5606 5634
mp 109 5532 5635
mp 113 1723 5636
= 1 2078
spec 115 1 1723
spec 114 2078 5639
subst 2765 5 1 5635 3020
subst 109 5 2078 2633 5641
mp 5638 5640 5642
mp 5522 5637 5643
intro 5644
intro 5645
gen 5646
mp 5527 5528 5647
imp 2689 1672
all 5649
all 5650
= 419 2696
imp 5652 89
all 5653
imp 5654 89
+ 2701 117
= 17 5656
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
imp 5655 5661
imp 5662 89
imp 5663 89
imp 5651 5664
imp 5665 89
imp 5666 89
imp 361 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
spec 4535 140 4536
+ 132 251
= 25 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 4541 5684
imp 5685 89
= 8 2421
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 911 5691
imp 5692 89
imp 370 3217
all 5694
imp 5695 89
+ 230 228
= 8 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 3756 5702
imp 5703 89
imp 5695 199
imp 5696 109
imp 5706 89
imp 5705 5707
s 2685
= 174 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 1672
all 5714
all 5715
s 2694
* 5717 5
s 5718
= 229 5719
imp 5720 89
all 5721
imp 5722 89
* 1 5719
+ 5724 132
= 17 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5723 5730
imp 5731 89
imp 5732 89
imp 5716 5733
imp 5734 89
imp 5735 89
imp 361 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 3224 2873
all 5745
all 5746
= 229 3229
imp 5748 89
all 5749
imp 5750 89
+ 3234 132
= 17 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5751 5757
imp 5758 89
imp 5759 89
imp 5747 5760
imp 5761 89
imp 5762 89
imp 361 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 3178 2873
all 5772
all 5773
imp 5774 3199
imp 5775 89
imp 5776 89
imp 361 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 485 3259
all 5786
imp 5787 1126
imp 5787 89
imp 5789 1128
imp 5790 89
imp 5788 5791
imp 5792 89
imp 5785 5793
imp 5771 5794
+ 1631 530
= 174 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 2965
all 5801
all 5802
* 5709 5
s 5804
= 229 5805
imp 5806 89
all 5807
imp 5808 89
* 1 5805
+ 5810 132
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
imp 5818 89
imp 5803 5819
imp 5820 89
imp 5821 89
imp 361 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
s 5796
= 174 5831
imp 5832 89
all 5833
imp 5834 89
imp 5835 2965
all 5836
all 5837
s 5709
* 5839 5
s 5840
= 419 5841
imp 5842 89
all 5843
imp 5844 89
* 1 5841
+ 5846 117
= 17 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5845 5852
imp 5853 89
imp 5854 89
imp 5838 5855
imp 5856 89
imp 5857 89
imp 361 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
= 59 1139
imp 5867 89
all 5868
imp 5869 89
imp 5870 375
imp 534 5871
all 5872
imp 5873 1126
imp 5873 89
imp 5875 1128
imp 5876 89
imp 5874 5877
imp 5878 89
imp 5866 5879
imp 5830 5880
all 5881
spec 4979 138 4980
spec 5882 1 5883
spec 5795 5 5884
mp 5675 5885 1723
= 1 1385
subst 5887 3050 3054 3171 3168
subst 3057 3054 3050 5888 3109
subst 5424 3051 3050 5889 1723
mp 5744 5886 5890
mp 5706 1723 1723
intro 5892
intro 5893
mp 5708 5891 5894
intro 5895
dne 5896
mp 5696 5897 1723
subst 2765 5 1 5898 3020
= 8 5679
imp 5900 89
all 5901
imp 5902 89
mp 911 1723 1723
= 3635 5679
imp 5905 89
all 5906
imp 5907 89
= 25 3699
imp 5909 89
all 5910
imp 5911 89
imp 3708 113
imp 5912 5913
spec 130 1 1723
spec 129 1190 5915
spec 5914 5480 5916
mp 5690 5917 1723
= 118 251
imp 5919 89
all 5920
imp 5921 89
= 133 132
imp 5923 89
all 5924
imp 5925 89
= 3704 831
imp 5927 89
all 5928
imp 5929 89
imp 911 5930
imp 3870 5931
+ 475 17
+ 5933 1
+ 475 5
= 5934 5935
imp 5936 89
all 5937
imp 5938 89
imp 113 5939
imp 3874 5940
all 5941
= 3882 117
imp 5943 89
all 5944
imp 5945 89
+ 3304 1
= 5947 140
imp 5948 89
all 5949
imp 5950 89
imp 113 5951
imp 5946 5952
all 5953
all 5954
spec 149 117 1723
spec 5955 117 5956
spec 5942 17 5957
spec 5932 173 5958
spec 97 117 1723
mp 5926 5959 5960
spec 107 17 1723
mp 5922 5961 5962
mp 5908 5918 5963
mp 5903 5904 5964
intro 5965
subst 5704 1 5 5899 5966
mp 5686 1723 5967
intro 5968
mp 5705 1723 1723
intro 5970
intro 5971
mp 5708 5891 5972
intro 5973
dne 5974
mp 5695 5975 1723
subst 2765 5 198 5976 3020
= 7 5679
imp 5978 89
all 5979
imp 5980 89
= 133 6
imp 5982 89
all 5983
imp 5984 89
= 3078 17
imp 5986 89
all 5987
imp 5988 89
= 3078 5
imp 5990 89
all 5991
imp 5992 89
imp 113 5993
imp 5989 5994
all 5995
spec 130 117 1723
spec 5996 1 5997
spec 4545 198 5998
mp 911 5999 1723
spec 107 1 1723
mp 107 6000 6001
mp 5985 1723 6002
= 7 6
imp 6004 89
all 6005
imp 6006 89
= 174 173
imp 6008 89
all 6009
imp 6010 89
imp 191 191
imp 6011 6012
= 419 5
imp 6014 89
all 6015
imp 6016 89
imp 113 6017
imp 4908 6018
all 6019
spec 130 198 1723
spec 6020 198 6021
spec 6013 5480 6022
= 198 198
imp 2069 191
spec 115 198 1723
spec 6025 198 6026
refl 198
law 6028
mp 6024 6027 6029
mp 6007 6023 6030
= 2423 5679
imp 6032 89
all 6033
imp 6034 89
= 7 2422
imp 6036 89
all 6037
imp 6038 89
s 3699
= 174 6040
imp 6041 89
all 6042
imp 6043 89
+ 6040 1
= 6045 5
imp 6046 89
all 6047
imp 6048 89
imp 6049 191
imp 6044 6050
s 1190
spec 6020 6052 6021
spec 6051 5480 6053
spec 180 1 1723
spec 179 1190 6055
mp 5690 6056 1723
mp 6039 6054 6057
= 6052 5480
= 2422 1
imp 6060 6049
spec 115 6052 1723
spec 6061 5480 6062
+ 51 3729
= 1 5679
= 5679 1
+ 117 3058
+ 132 3060
= 6068 1
+ 51 1190
+ 51 2421
= 6071 346
refl 6070
law 6073
subst 6072 1190 3729 3739 6074
spec 3392 17 3398
subst 6069 6070 6064 6075 6076
= 5679 133
refl 5480
law 6079
subst 6078 173 3058 3105 6080
subst 6066 6067 6064 6077 6081
subst 6065 5480 6064 6082 6080
+ 3729 51
+ 3658 51
= 6085 1
+ 17 3060
spec 3119 117 3125
+ 17 3090
+ 117 3127
= 6090 118
refl 6089
law 6092
subst 6091 3090 3060 3421 6093
+ 117 133
= 3659 6095
spec 3142 117 3143
spec 6096 51 6097
subst 6086 6089 6087 6094 6098
subst 6086 6087 6064 6088 6099
s 3729
= 1 6085
+ 3729 0
s 6103
+ 3658 0
s 6105
= 6106 198
add0 3729
law 6108
refl 6104
law 6110
subst 6107 6103 3729 6109 6111
addS 3729 0
law 6113
subst 6086 6104 6101 6112 6114
refl 6084
law 6116
subst 6102 6084 6101 6115 6117
= 2422 198
refl 6052
law 6120
subst 6119 1190 3729 3739 6121
subst 6060 6101 6084 6118 6122
subst 6060 6084 6064 6100 6123
subst 6060 6064 5480 6083 6124
mp 6059 6063 6125
mp 6035 6058 6126
mp 5981 6031 6127
mp 5981 6003 6128
intro 6129
subst 5704 198 5 5977 6130
mp 5686 1723 6131
intro 6132
mp 5696 5969 6133
intro 6134
dne 6135
intro 6136
mp 5690 1723 1723
intro 6138
intro 6139
mp 5692 1723 6140
intro 6141
dne 6142
mp 5690 6137 6143
intro 6144
intro 5904
intro 6146
mp 5692 1723 6147
intro 6148
dne 6149
mp 911 6145 6150
intro 6151
imp 5747 3243
imp 6153 89
imp 6154 89
imp 361 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
= 8 3699
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 3756 6168
imp 6169 89
imp 6163 6170
spec 6171 1 1723
mp 5675 6172 1723
mp 5693 6152 6173
mp 5686 1723 6174
intro 6175
gen 6176
mp 5677 5678 6177
intro 6178
dne 6179
intro 6180
gen 6181
intro 6182
gen 6183
mp 5491 5648 6184
intro 6185
gen 6186
gen 6187
gen 6188
mp 1204 5452 6189
intro 6190
+ 498 1
= 6192 1100
imp 6193 89
all 6194
imp 6195 89
+ 1105 228
= 17 6197
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
imp 6196 6202
imp 6203 89
imp 6204 89
imp 1097 6205
imp 6206 89
imp 6207 89
imp 361 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
all 6214
imp 6215 89
= 229 2820
imp 6217 89
all 6218
imp 6219 89
+ 2825 132
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6228 89
imp 4272 6229
imp 6230 89
imp 6231 89
imp 361 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 4283 109
imp 6240 6241
imp 4319 109
imp 4611 6243
all 6244
spec 5601 173 5602
spec 6245 1 6246
spec 6242 6 6247
mp 1125 6248 1723
imp 634 2846
all 6250
= 1055 2820
imp 6252 89
all 6253
imp 6254 89
+ 2825 251
= 17 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6255 6261
imp 6262 89
imp 6263 89
imp 4272 6264
imp 6265 89
imp 6266 89
imp 361 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6251 6275
imp 4296 6276
imp 480 1672
all 6278
all 6279
imp 6280 1068
imp 6281 89
imp 6282 89
imp 361 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 378 6291
imp 2300 6292
all 6293
spec 1083 117 1723
spec 6294 17 6295
spec 6277 5 6296
mp 624 6297 1723
mp 584 6298 1723
mp 6216 6249 6299
intro 6300
mp 1127 1723 6301
imp 1097 2785
imp 6303 89
imp 6304 89
imp 361 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
spec 6242 5 6247
mp 1125 6314 1723
imp 6251 89
imp 6316 4283
imp 4296 6317
imp 6280 514
imp 6319 89
imp 6320 89
imp 361 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 398 6329
imp 2300 6330
all 6331
spec 1052 117 1723
spec 6332 17 6333
spec 6318 5 6334
mp 624 6335 1723
mp 586 6336 1723
mp 6313 6315 6337
intro 6338
mp 1129 6302 6339
intro 6340
intro 6341
intro 6342
gen 6343
gen 6344
gen 6345
gen 6346
mp 1138 6191 6347
intro 6348
imp 525 89
all 6350
imp 6351 89
imp 1087 6352
all 6353
imp 443 89
all 6355
imp 6356 89
ind 1087
spec 6355 0 1723
spec 658 1 1723
mp 658 6359 6360
intro 6361
mp 6357 6358 6362
imp 1125 89
all 6364
imp 6365 89
spec 6364 1 1723
imp 586 1125
imp 573 6368
imp 480 1157
all 6370
all 6371
imp 6372 514
imp 6373 89
imp 6374 89
imp 361 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 638 6383
imp 2244 6384
all 6385
spec 1052 17 1723
spec 6386 5 6387
spec 6369 1 6388
mp 1045 6389 1723
mp 1048 6390 1723
mp 525 6367 6391
intro 6392
mp 6366 1723 6393
intro 6394
spec 6364 198 1723
= 1055 1100
imp 6397 89
all 6398
imp 6399 89
+ 1105 251
= 17 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6400 6406
imp 6407 89
imp 6408 89
imp 1097 6409
imp 6410 89
imp 6411 89
imp 361 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 584 6420
imp 573 6421
imp 6372 1068
imp 6423 89
imp 6424 89
imp 361 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 636 6433
imp 2244 6434
all 6435
spec 1083 17 1723
spec 6436 5 6437
spec 6422 1 6438
mp 1045 6439 1723
mp 1047 6440 1723
mp 1079 6396 6441
intro 6442
mp 6366 1723 6443
intro 6444
mp 1048 6395 6445
intro 6446
dne 6447
mp 6366 1723 6448
intro 6449
gen 6450
mp 1086 1723 6451
intro 6452
dne 6453
intro 6454
gen 6455
mp 6354 6363 6456
gen 6457
mp 1089 6349 6458
intro 6459
+ 1098 1
= 6461 2820
imp 6462 89
all 6463
imp 6464 89
+ 2825 231
= 17 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 6473 89
imp 4272 6474
imp 6475 89
imp 6476 89
imp 361 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
= 7 756
imp 6486 89
all 6487
imp 6488 89
* 1 756
+ 6490 5
= 475 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6489 6496
imp 6497 89
imp 6498 297
imp 2814 6499
all 6500
all 6501
imp 6502 89
imp 6473 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 878 297
imp 2908 6511
all 6512
all 6513
imp 6514 89
imp 2927 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
= 530 966
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 964 6528
imp 6529 89
imp 6530 297
imp 958 6531
all 6532
all 6533
imp 6534 89
imp 954 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
all 6543
all 6544
spec 989 5 1723
spec 6545 1 6546
spec 987 251 6547
spec 6523 173 6548
+ 2818 1
= 6550 2914
imp 6551 89
all 6552
imp 6553 89
+ 2919 476
= 17 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6554 6560
imp 6561 89
imp 6562 89
imp 4308 6563
imp 6564 89
imp 6565 89
imp 361 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
+ 2912 1
= 6575 4654
imp 6576 89
all 6577
imp 6578 89
+ 4659 1090
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 6587 89
imp 4651 6588
imp 6589 89
imp 6590 89
imp 361 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 4922 6473
= 5293 2820
imp 6601 89
all 6602
imp 6603 89
+ 2825 230
= 17 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6604 6610
imp 6611 89
imp 4924 6612
imp 6613 89
imp 6600 6614
imp 6615 89
= 117 354
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 352 6621
imp 6622 89
= 230 290
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 288 6628
imp 6629 89
= 230 389
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 387 6635
imp 6636 89
imp 1665 6637
= 230 403
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 402 6643
imp 6644 89
imp 1667 6645
imp 6646 89
imp 6638 6647
imp 6648 89
imp 6630 6649
imp 2908 6650
all 6651
all 6652
= 117 6555
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6554 6658
imp 6659 89
imp 6660 89
imp 6653 6661
imp 6662 89
imp 6663 89
imp 6623 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
spec 6597 5 1723
spec 6667 1 1723
s 2050
= 346 6672
imp 6673 89
all 6674
imp 6675 89
* 1 6672
+ 6677 0
= 132 6678
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
imp 6676 6683
imp 6684 89
= 346 476
imp 6686 89
all 6687
imp 6688 89
= 346 1090
imp 6690 89
all 6691
imp 6692 89
* 51 132
s 6694
= 7 6695
imp 6696 89
all 6697
imp 6698 89
* 1 6695
+ 6700 5
= 230 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6699 6706
imp 6707 89
s 2048
= 7 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 5
= 117 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
imp 6708 6722
imp 6693 6723
spec 6501 0 1723
spec 6724 0 6725
spec 450 230 1723
mp 6689 6726 6727
mp 6685 6728 1723
mp 361 1723 6729
= 5 366
imp 6731 89
* 381 230
s 6733
= 380 6734
imp 6735 89
all 6736
imp 6737 89
* 1 6734
+ 6739 6
= 475 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6738 6745
imp 6746 89
+ 381 1
= 6748 2725
imp 6749 89
all 6750
imp 6751 89
= 1055 2904
imp 6753 89
all 6754
imp 6755 89
* 1054 475
s 6757
= 7 6758
imp 6759 89
all 6760
imp 6761 89
* 1 6758
+ 6763 5
= 366 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6762 6769
imp 6770 89
* 1054 132
s 6772
= 7 6773
imp 6774 89
all 6775
imp 6776 89
* 1 6773
+ 6778 5
= 230 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6777 6784
imp 6785 89
imp 6771 6786
imp 6756 6787
imp 973 6498
imp 4648 6789
all 6790
spec 6791 6 1723
spec 6788 198 6792
= 1055 6
imp 6794 89
all 6795
imp 6796 89
imp 6017 6797
spec 180 6 1723
spec 6798 366 6799
mp 1208 6800 1723
mp 6752 6793 6801
imp 1150 6747
= 7 6734
imp 6804 89
all 6805
imp 6806 89
+ 6739 5
= 475 6808
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 1152 6815
imp 6816 89
imp 6803 6817
= 419 530
imp 6819 89
all 6820
imp 6821 89
* 251 475
s 6823
= 7 6824
imp 6825 89
all 6826
imp 6827 89
* 1 6824
+ 6829 5
= 366 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6828 6835
imp 6836 89
imp 1663 582
all 6838
= 380 6758
imp 6840 89
all 6841
imp 6842 89
+ 6763 6
= 366 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6843 6849
imp 6850 89
imp 6839 6851
imp 6839 89
imp 6853 6771
imp 6854 89
imp 6852 6855
imp 6856 89
imp 6837 6857
imp 6822 6858
* 381 366
s 6860
= 380 6861
imp 6862 89
all 6863
imp 6864 89
* 1 6861
+ 6866 6
= 481 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6865 6872
imp 6873 89
imp 2866 6874
= 7 6861
imp 6876 89
all 6877
imp 6878 89
+ 6866 5
= 481 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
imp 2868 6887
imp 6888 89
imp 6875 6889
imp 6890 89
imp 973 6891
imp 4553 6892
all 6893
spec 6894 5 1723
spec 6859 1 6895
mp 1208 6896 1723
all 6791
imp 4725 1006
all 6899
all 6900
= 419 2904
imp 6902 89
all 6903
imp 6904 89
imp 338 6837
imp 6905 6906
imp 6901 6907
s 1691
= 174 6909
imp 6910 89
all 6911
imp 6912 89
* 173 530
s 6914
= 7 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 5
= 1144 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
imp 6928 973
imp 6913 6929
all 6930
all 6931
imp 6498 973
imp 4648 6933
imp 6932 6934
all 6935
* 173 1144
s 6937
= 7 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 5
= 1631 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
imp 6951 1005
imp 863 6952
all 6953
all 6954
imp 878 1005
imp 1013 6956
imp 6955 6957
all 6958
all 6959
* 173 1631
s 6961
= 7 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 5
= 1691 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
= 1144 871
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 869 6980
imp 6981 89
imp 6975 6982
imp 863 6983
all 6984
all 6985
= 481 919
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 917 6991
imp 6992 89
imp 6993 6928
imp 1013 6994
imp 6986 6995
all 6996
all 6997
all 6998
* 173 1691
s 7000
= 7 7001
imp 7002 89
all 7003
imp 7004 89
* 1 7001
+ 7006 5
= 2952 7007
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
imp 7005 7012
imp 7013 89
imp 7014 878
imp 863 7015
all 7016
all 7017
imp 1020 6951
imp 1013 7019
imp 7018 7020
all 7021
all 7022
all 7023
all 7024
= 4765 998
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 996 7030
imp 7031 89
imp 7032 878
imp 863 7033
all 7034
all 7035
= 1691 871
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 869 7041
imp 7042 89
imp 1020 7043
imp 1013 7044
imp 7036 7045
all 7046
all 7047
all 7048
all 7049
all 7050
spec 1029 230 1723
spec 7051 132 7052
spec 7025 117 7053
spec 6999 17 7054
spec 6960 1090 7055
spec 6936 5 7056
spec 6908 1 7057
mp 6898 7058 1723
mp 2814 7059 1723
mp 297 7060 1723
mp 6498 6897 7061
mp 6803 1723 1723
intro 7063
intro 7064
mp 6818 7062 7065
intro 7066
dne 7067
mp 1150 7068 1723
mp 6747 6802 7069
intro 7070
mp 1151 1723 7071
spec 6788 1 6792
mp 6752 7073 6801
mp 6816 1723 1723
intro 7075
intro 7076
mp 6818 7062 7077
intro 7078
dne 7079
mp 1152 7080 1723
mp 6815 7074 7081
intro 7082
mp 1153 7072 7083
intro 7084
intro 7085
= 25 481
imp 7087 89
all 7088
imp 7089 89
imp 5529 89
imp 7091 6017
imp 126 7092
spec 215 5 1723
spec 7093 366 7094
= 419 6
imp 7096 89
all 7097
imp 7098 89
imp 7099 126
spec 690 5 1723
spec 7100 366 7101
mp 2814 7102 1723
mp 7090 7095 7103
mp 6732 7104 1723
mp 1208 7086 7105
mp 1156 1723 7106
intro 7107
imp 1663 1274
all 7109
* 379 132
s 7111
= 6748 7112
imp 7113 89
all 7114
imp 7115 89
* 1 7112
+ 7117 173
= 230 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7116 7123
imp 7124 89
imp 7110 7125
imp 7110 89
= 174 7112
imp 7128 89
all 7129
imp 7130 89
+ 7117 17
= 230 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7127 7139
imp 7140 89
imp 7126 7141
imp 7142 89
subst 2765 5 366 1723 3020
imp 1148 375
imp 1663 7145
all 7146
* 4729 132
s 7148
= 380 7149
imp 7150 89
all 7151
imp 7152 89
* 1 7149
+ 7154 6
= 230 7155
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
imp 7153 7160
imp 7161 89
imp 7147 7162
imp 7147 89
= 7 7149
imp 7165 89
all 7166
imp 7167 89
+ 7154 5
= 230 7169
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
imp 7164 7176
imp 7177 89
imp 7163 7178
imp 7179 89
* 2725 117
s 7181
= 7 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 5
= 132 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
+ 1090 1
= 7196 7182
imp 7197 89
all 7198
imp 7199 89
+ 7187 366
= 132 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7200 7206
imp 7207 89
+ 2725 1
* 2904 132
s 7210
= 7209 7211
imp 7212 89
all 7213
imp 7214 89
* 1 7211
+ 7216 481
= 230 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 89
imp 7215 7222
imp 7223 89
= 7 7211
imp 7225 89
all 7226
imp 7227 89
+ 7216 5
= 230 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7228 7234
imp 7235 89
= 366 1
imp 7236 7237
imp 7224 7238
* 4644 230
s 7240
= 174 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 17
= 475 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
= 7 7241
imp 7255 89
all 7256
imp 7257 89
+ 7246 5
= 475 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 109
imp 7254 7267
all 7268
= 174 6824
imp 7270 89
all 7271
imp 7272 89
+ 6829 17
= 366 7274
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
imp 7273 7279
imp 7280 89
imp 6837 109
imp 7281 7282
all 7283
all 7284
= 481 319
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 317 7290
imp 7291 89
= 481 331
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
imp 330 7297
imp 7298 89
imp 7299 109
imp 7292 7300
all 7301
all 7302
all 7303
spec 344 117 1723
spec 7304 17 7305
spec 7285 366 7306
spec 7269 475 7307
spec 7239 1 7308
* 2725 230
s 7310
= 7196 7311
imp 7312 89
all 7313
imp 7314 89
* 1 7311
+ 7316 366
= 475 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7315 7322
imp 7323 89
= 7209 2725
imp 7325 89
all 7326
imp 7327 89
+ 2904 1
= 7329 2904
imp 7330 89
all 7331
imp 7332 89
* 2904 475
s 7334
= 7 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 5
= 366 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
imp 7348 7236
imp 7333 7349
spec 6791 366 1723
spec 7350 475 7351
spec 97 1090 1723
mp 7328 7352 7353
mp 7324 7354 1723
mp 7208 7309 7355
= 174 796
imp 7357 89
all 7358
imp 7359 89
* 1 796
+ 7361 17
= 230 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
subst 7369 5 366 1723 1723
mp 7195 7356 7370
subst 7180 475 1 7371 1723
subst 7143 366 5 7144 7372
mp 1156 1723 7373
intro 7374
mp 6732 7108 7375
intro 7376
dne 7377
intro 7378
intro 7379
gen 7380
gen 7381
mp 4272 1723 7382
mp 6473 7383 1723
intro 7384
mp 6476 6730 7385
intro 7386
mp 6479 6671 7387
intro 7388
mp 6669 6670 7389
intro 7390
intro 7391
intro 1723
mp 6600 1723 7393
mp 4922 1723 1723
intro 7395
dne 7396
intro 7397
mp 6613 7394 7398
intro 7399
mp 6616 7392 7400
intro 7401
mp 6502 1723 1723
intro 7403
intro 7404
mp 6504 1723 7405
intro 7406
dne 7407
mp 6502 7402 7408
intro 7409
mp 6473 1723 1723
intro 7411
intro 7412
mp 6504 1723 7413
intro 7414
dne 7415
mp 6473 7410 7416
intro 7417
mp 6505 7418 1723
mp 6599 1723 7419
intro 7420
gen 7421
mp 6507 1723 7422
intro 7423
dne 7424
mp 6574 1723 7425
intro 7426
gen 7427
mp 6510 6549 7428
intro 7429
dne 7430
intro 7431
mp 954 1723 1723
intro 7433
intro 7434
mp 1035 1723 7435
intro 7436
dne 7437
mp 954 7432 7438
intro 7439
mp 1033 1723 1723
intro 7441
intro 7442
mp 1035 1723 7443
intro 7444
dne 7445
mp 1033 7440 7446
intro 7447
mp 1036 1723 1723
intro 7449
intro 7450
mp 1038 1723 7451
intro 7452
dne 7453
mp 1036 7448 7454
intro 7455
mp 361 1723 1723
intro 7457
intro 7458
mp 1038 1723 7459
intro 7460
dne 7461
mp 361 7456 7462
intro 7463
mp 1039 7464 1723
mp 6485 1723 7465
intro 7466
gen 7467
mp 1041 1723 7468
intro 7469
dne 7470
mp 6216 1723 7471
intro 7472
gen 7473
mp 1044 1723 7474
intro 7475
dne 7476
intro 7477
intro 7478
gen 7479
gen 7480
gen 7481
mp 1084 6460 7482
intro 7483
imp 6612 89
imp 4272 7485
imp 7486 89
imp 7487 89
imp 361 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 6612 6503
imp 7497 89
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
all 7502
spec 6523 17 6548
+ 476 1
= 7505 2914
imp 7506 89
all 7507
imp 7508 89
+ 2919 475
= 17 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7509 7515
imp 7516 89
imp 7517 89
imp 4308 7518
imp 7519 89
imp 7520 89
imp 361 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
= 7196 4654
imp 7530 89
all 7531
imp 7532 89
+ 4659 366
= 17 7534
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
imp 7533 7539
imp 7540 89
imp 7541 89
imp 4651 7542
imp 7543 89
imp 7544 89
imp 361 7545
imp 7546 89
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
= 117 7510
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7509 7558
imp 7559 89
imp 7560 89
imp 6653 7561
imp 7562 89
imp 7563 89
imp 6623 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
spec 7551 5 1723
spec 7567 1 1723
mp 6612 7383 1723
intro 7572
mp 7487 6730 7573
intro 7574
mp 7490 7571 7575
intro 7576
mp 7569 7570 7577
intro 7578
intro 7579
mp 6600 1723 7398
mp 6613 7581 7393
intro 7582
mp 6616 7580 7583
intro 7584
mp 7497 1723 7405
intro 7586
dne 7587
mp 6502 7585 7588
intro 7589
mp 6612 1723 1723
intro 7591
intro 7592
mp 7497 1723 7593
intro 7594
dne 7595
mp 6612 7590 7596
intro 7597
mp 7498 7598 1723
mp 7553 1723 7599
intro 7600
gen 7601
mp 7500 1723 7602
intro 7603
dne 7604
mp 7529 1723 7605
intro 7606
gen 7607
mp 7503 7504 7608
intro 7609
dne 7610
intro 7611
mp 954 7612 7438
intro 7613
mp 1033 7614 7446
intro 7615
mp 1036 7616 7454
intro 7617
mp 361 7618 7462
intro 7619
mp 1039 7620 1723
mp 7496 1723 7621
intro 7622
gen 7623
mp 1041 1723 7624
intro 7625
dne 7626
mp 6313 1723 7627
intro 7628
gen 7629
mp 1044 1723 7630
intro 7631
dne 7632
intro 7633
intro 7634
gen 7635
gen 7636
gen 7637
mp 1053 7484 7638
intro 7639
* 251 366
s 7641
= 7 7642
imp 7643 89
all 7644
imp 7645 89
* 1 7642
+ 7647 5
= 481 7648
imp 7649 89
all 7650
imp 7651 89
imp 7652 89
imp 7646 7653
imp 7654 89
imp 7655 89
all 7656
imp 1005 89
all 7658
imp 7659 89
= 1144 290
imp 7661 89
all 7662
imp 7663 89
imp 7664 89
imp 288 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
all 7670
spec 473 475 1723
spec 7671 230 7672
spec 7660 5 7673
= 174 7642
imp 7675 89
all 7676
imp 7677 89
+ 7647 17
= 481 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
* 228 481
s 7687
= 7 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 5
= 530 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
= 174 759
imp 7702 89
all 7703
imp 7704 89
* 1 759
+ 7706 17
= 475 7707
imp 7708 89
all 7709
imp 7710 89
imp 7711 89
imp 7705 7712
imp 7713 89
= 7 759
imp 7715 89
all 7716
imp 7717 89
+ 7706 5
= 475 7719
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 7718 7724
imp 7725 89
* 228 475
s 7727
= 174 7728
imp 7729 89
all 7730
imp 7731 89
* 1 7728
+ 7733 17
= 366 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7732 7739
imp 7740 89
= 7 7728
imp 7742 89
all 7743
imp 7744 89
+ 7733 5
= 366 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7745 7751
imp 7752 89
imp 7753 109
imp 7741 7754
s 1860
= 174 7756
imp 7757 89
all 7758
imp 7759 89
* 1 7756
+ 7761 17
= 481 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 7760 7767
imp 7768 89
= 7 7756
imp 7770 89
all 7771
imp 7772 89
+ 7761 5
= 481 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
imp 7781 109
imp 7769 7782
all 7783
* 251 481
s 7785
= 174 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 17
= 530 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
= 7 7786
imp 7800 89
all 7801
imp 7802 89
+ 7791 5
= 530 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7803 7809
imp 7810 89
imp 7811 109
imp 7799 7812
all 7813
all 7814
= 1144 319
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 317 7820
imp 7821 89
= 1144 331
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 330 7827
imp 7828 89
imp 7829 109
imp 7822 7830
all 7831
all 7832
all 7833
spec 344 230 1723
spec 7834 132 7835
spec 7815 17 7836
spec 7784 1 7837
spec 7755 5 7838
= 419 132
imp 7840 89
all 7841
imp 7842 89
= 229 230
imp 7844 89
all 7845
imp 7846 89
imp 7701 7753
imp 7847 7848
imp 958 6929
all 7850
spec 7851 17 1723
spec 7849 1 7852
mp 7843 7853 1723
mp 7655 7854 1723
mp 7726 7839 7855
mp 7714 7856 1723
subst 7701 1 5 7857 1723
mp 7686 1723 7858
intro 7859
gen 7860
mp 7657 7674 7861
intro 7862
dne 7863
intro 7864
intro 7865
intro 7866
gen 7867
gen 7868
gen 7869
gen 7870
gen 7871
gen 7872
gen 7873
mp 1030 7640 7874
intro 7875
imp 747 706
imp 667 7877
all 7878
+ 5283 1
= 7880 5
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7879 7885
imp 7886 89
imp 7887 89
imp 667 7888
imp 7889 89
imp 7890 89
all 7891
+ 2253 1
= 7893 5
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 709 7898
imp 7899 89
imp 7900 89
imp 667 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
spec 719 118 1723
spec 7906 5 7907
imp 1005 297
imp 529 7909
all 7910
all 7911
imp 7912 89
imp 612 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 973 926
imp 958 7922
all 7923
all 7924
imp 7925 89
all 7926
= 8 230
imp 7928 89
all 7929
imp 7930 89
imp 7931 706
imp 667 7932
all 7933
imp 1005 926
imp 529 7935
all 7936
all 7937
imp 7938 89
all 7939
imp 7940 89
imp 5993 7941
imp 7934 7942
imp 667 7943
= 3882 5
imp 7945 89
all 7946
imp 7947 89
imp 6928 926
imp 863 7949
all 7950
all 7951
imp 7952 89
all 7953
imp 7954 89
imp 7948 7955
imp 709 7956
imp 667 7957
all 7958
= 3897 5
imp 7960 89
all 7961
imp 7962 89
= 1631 871
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 869 7968
imp 7969 89
imp 7970 926
imp 863 7971
all 7972
all 7973
imp 7974 89
all 7975
imp 7976 89
imp 7963 7977
imp 709 7978
imp 667 7979
all 7980
all 7981
spec 939 132 1723
spec 7982 117 7983
spec 7959 17 7984
spec 7944 1 7985
mp 667 7986 1723
mp 7879 7987 1723
= 3066 5283
imp 7989 89
all 7990
imp 7991 89
= 3078 2253
imp 7993 89
all 7994
imp 7995 89
imp 7897 5993
imp 7996 7997
= 3882 17
imp 7999 89
all 8000
imp 8001 89
imp 113 7948
imp 8002 8003
all 8004
spec 130 132 1723
spec 8005 3139 8006
spec 7998 1 8007
= 3139 3139
spec 7990 5 1723
refl 3139
law 8011
mp 8009 8010 8012
intro 8013
mp 7992 8008 8014
mp 7884 8015 1723
mp 3756 7988 8016
imp 6928 297
imp 1208 8018
all 8019
all 8020
imp 8021 89
imp 5544 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
* 231 117
s 8031
= 229 8032
imp 8033 89
all 8034
imp 8035 89
* 1 8032
+ 8037 132
= 5 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8036 8043
imp 8044 89
= 132 6491
imp 8046 89
all 8047
imp 8048 89
imp 8049 89
imp 6489 8050
imp 8051 89
= 117 6491
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 6489 8057
imp 8058 89
imp 8052 8059
imp 529 8060
all 8061
all 8062
imp 8063 89
imp 8045 8064
imp 8065 89
imp 8066 89
all 8067
imp 7931 374
imp 667 8069
all 8070
= 8 475
imp 8072 89
all 8073
imp 8074 89
imp 8075 581
imp 667 8076
all 8077
* 476 132
s 8079
= 174 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 17
= 5 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
= 230 871
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 869 8098
imp 8099 89
imp 8100 885
imp 1208 8101
all 8102
all 8103
imp 8104 89
imp 8093 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 702 8110
imp 8078 8111
imp 849 8112
imp 702 577
imp 667 8114
all 8115
= 5 7707
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 7705 8121
imp 8122 89
= 475 966
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 964 8128
imp 8129 89
= 117 966
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 964 8135
imp 8136 89
imp 8130 8137
imp 863 8138
all 8139
all 8140
imp 8141 89
imp 8123 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 747 8147
imp 8116 8148
imp 743 8149
all 8150
spec 901 1 1723
spec 900 5 8152
spec 8151 117 8153
spec 8113 17 8154
mp 663 8155 1723
mp 8071 8156 1723
= 7893 17
imp 8158 89
all 8159
imp 8160 89
= 118 2253
imp 8162 89
all 8163
imp 8164 89
= 133 2256
imp 8166 89
all 8167
imp 8168 89
+ 2256 1
= 8170 5
imp 8171 89
all 8172
imp 8173 89
imp 8174 911
imp 8169 8175
spec 4546 5283 4547
spec 8176 5 8177
+ 17 230
= 8179 5283
spec 8163 230 1723
spec 2045 230 2046
mp 8180 8181 8182
intro 8183
mp 8165 8178 8184
mp 8161 8185 1723
mp 122 8157 8186
= 7505 2878
imp 8188 89
all 8189
imp 8190 89
+ 2883 475
= 17 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 6951 297
imp 2860 8200
all 8201
all 8202
imp 8203 89
imp 8199 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
spec 8210 1 1723
imp 1005 8059
imp 529 8214
all 8215
all 8216
imp 8217 89
imp 8045 8218
imp 8219 89
spec 8025 17 1723
mp 8045 1723 1723
= 419 481
imp 8223 89
all 8224
imp 8225 89
= 230 6830
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 6828 8231
imp 8232 89
= 132 6830
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 6828 8238
imp 8239 89
imp 8233 8240
imp 8226 8241
= 230 966
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 964 8247
imp 8248 89
imp 8130 8249
imp 2860 8250
all 8251
spec 8252 5 1723
spec 8242 1 8253
mp 529 8254 1723
* 251 530
s 8256
= 7 8257
imp 8258 89
all 8259
imp 8260 89
* 1 8257
+ 8262 5
= 1144 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
imp 8270 8233
imp 8226 8271
imp 6951 8130
imp 2860 8273
all 8274
spec 8275 5 1723
spec 8272 1 8276
mp 529 8277 1723
mp 1005 8278 1723
mp 8052 8255 8279
intro 8280
intro 8281
gen 8282
gen 8283
mp 8217 8222 8284
intro 8285
mp 8220 8221 8286
intro 8287
mp 8027 8213 8288
intro 8289
intro 8290
mp 8063 1723 1723
intro 8292
intro 8293
mp 8065 1723 8294
intro 8295
dne 8296
mp 8063 8291 8297
intro 8298
intro 8222
intro 8300
mp 8065 1723 8301
intro 8302
dne 8303
mp 8045 8299 8304
intro 8305
mp 8066 8306 1723
mp 8212 1723 8307
intro 8308
gen 8309
mp 8068 8187 8310
intro 8311
dne 8312
mp 8030 1723 8313
intro 8314
gen 8315
mp 7927 8017 8316
intro 8317
dne 8318
intro 8319
mp 7884 1723 1723
intro 8321
intro 8322
mp 7886 1723 8323
intro 8324
dne 8325
mp 7884 8320 8326
intro 8327
mp 7879 1723 1723
intro 8329
intro 8330
mp 7886 1723 8331
intro 8332
dne 8333
mp 7879 8328 8334
intro 8335
mp 7887 1723 1723
intro 8337
intro 8338
mp 7889 1723 8339
intro 8340
dne 8341
mp 7887 8336 8342
intro 8343
mp 667 1723 1723
intro 8345
intro 8346
mp 7889 1723 8347
intro 8348
dne 8349
mp 667 8344 8350
intro 8351
mp 7890 8352 1723
mp 7921 1723 8353
intro 8354
gen 8355
mp 7892 7908 8356
intro 8357
dne 8358
gen 8359
gen 8360
gen 8361
gen 8362
mp 990 7876 8363
intro 8364
= 174 132
imp 8366 89
all 8367
imp 8368 89
imp 973 8059
imp 8369 8370
all 8371
all 8372
imp 8373 89
all 8374
imp 8375 89
imp 702 8376
all 8377
= 25 17
imp 8379 89
all 8380
imp 8381 89
spec 8377 5 1723
spec 97 5 1723
mp 8382 8383 8384
intro 8385
= 174 228
imp 8387 89
all 8388
imp 8389 89
imp 8390 8370
all 8391
all 8392
imp 8393 89
all 8394
imp 8395 89
imp 794 8396
imp 8377 8397
all 8398
= 2 17
imp 8400 89
all 8401
imp 8402 89
imp 365 927
all 8404
all 8405
imp 8406 89
all 8407
imp 8408 89
imp 8403 8409
ind 8377
= 0 290
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
imp 288 8416
imp 8417 89
imp 6498 8418
imp 365 8419
all 8420
all 8421
spec 8407 0 1723
= 174 17
imp 8424 89
all 8425
imp 8426 89
spec 186 5 1723
= 419 0
imp 8429 89
all 8430
imp 8431 89
imp 102 6017
imp 8432 8433
= 229 17
imp 8435 89
all 8436
imp 8437 89
imp 113 4912
imp 8438 8439
all 8440
spec 130 6 1723
spec 8441 0 8442
spec 8434 5 8443
mp 365 8444 1723
spec 102 5 1723
mp 8403 8445 8446
mp 8427 8428 8447
intro 8448
dne 8449
intro 8450
intro 8451
gen 8452
gen 8453
mp 8422 8423 8454
intro 8455
intro 8456
mp 8410 8411 8457
mp 702 1723 1723
= 174 231
imp 8460 89
all 8461
imp 8462 89
imp 1005 885
imp 8463 8464
all 8465
all 8466
imp 8467 89
all 8468
imp 8469 89
imp 6837 89
all 8471
imp 973 89
all 8473
imp 8474 89
= 530 290
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 288 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
all 8485
spec 473 230 1723
spec 8486 132 8487
spec 8475 5 8488
imp 6928 8137
imp 480 8490
all 8491
all 8492
imp 8493 89
all 8494
imp 8495 89
= 174 2004
imp 8497 89
all 8498
imp 8499 89
* 1 2004
+ 8501 17
= 5 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8500 8507
imp 8508 89
imp 8249 8137
imp 958 8510
all 8511
all 8512
imp 8513 89
imp 8509 8514
imp 8515 89
imp 8516 89
all 8517
= 346 230
imp 8519 89
all 8520
imp 8521 89
imp 7931 634
imp 667 8523
all 8524
* 231 475
s 8526
= 174 8527
imp 8528 89
all 8529
imp 8530 89
* 1 8527
+ 8532 17
= 5 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8531 8538
imp 8539 89
= 475 998
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 996 8545
imp 8546 89
= 117 998
imp 8548 89
all 8549
imp 8550 89
imp 8551 89
imp 996 8552
imp 8553 89
imp 8547 8554
imp 529 8555
all 8556
all 8557
imp 8558 89
imp 8540 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
imp 7931 8564
imp 8525 8565
imp 8522 8566
= 346 475
imp 8568 89
all 8569
imp 8570 89
imp 702 370
imp 667 8572
all 8573
= 5 7679
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 7678 8579
imp 8580 89
= 366 6921
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 6919 8586
imp 8587 89
= 117 6921
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 6919 8593
imp 8594 89
imp 8588 8595
imp 863 8596
all 8597
all 8598
imp 8599 89
imp 8581 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8075 8605
imp 8574 8606
imp 8571 8607
all 8608
= 481 871
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 869 8614
imp 8615 89
imp 8616 885
imp 863 8617
all 8618
all 8619
imp 8620 89
imp 859 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 702 8626
imp 852 8627
imp 849 8628
all 8629
all 8630
spec 901 5 1723
spec 8631 117 8632
spec 8609 17 8633
spec 8567 1 8634
mp 743 8635 1723
= 8 366
imp 8637 89
all 8638
imp 8639 89
imp 8640 634
imp 667 8641
spec 8642 1 1723
mp 667 8643 1723
= 133 475
imp 8645 89
all 8646
imp 8647 89
= 25 230
imp 8649 89
all 8650
imp 8651 89
imp 3756 113
imp 8652 8653
spec 129 117 5915
spec 8654 230 8655
mp 747 8656 1723
mp 8648 8657 1723
mp 8075 8644 8658
intro 8659
intro 8660
gen 8661
mp 750 8636 8662
= 3882 132
imp 8664 89
all 8665
imp 8666 89
imp 7963 113
imp 7090 8668
spec 129 475 5915
spec 8669 117 8670
* 228 366
s 8672
= 7 8673
imp 8674 89
all 8675
imp 8676 89
* 1 8673
+ 8678 5
= 481 8679
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
imp 8677 8684
imp 8685 89
= 8 481
imp 8687 89
all 8688
imp 8689 89
imp 8686 8690
= 8 530
imp 8692 89
all 8693
imp 8694 89
imp 1005 8695
all 8696
= 8 1144
imp 8698 89
all 8699
imp 8700 89
imp 7667 8701
all 8702
all 8703
spec 906 475 1723
spec 8704 230 8705
spec 8697 17 8706
spec 8691 1 8707
mp 6837 8708 1723
mp 8640 8671 8709
mp 8667 8710 1723
mp 747 8663 8711
imp 6951 8554
imp 1094 8713
all 8714
all 8715
imp 8716 89
all 8717
imp 8718 89
spec 8717 1 1723
= 5 230
imp 8721 89
= 419 366
imp 8723 89
all 8724
imp 8725 89
= 475 7804
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 7803 8731
imp 8732 89
= 132 7804
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 7803 8738
imp 8739 89
imp 8733 8740
imp 8726 8741
= 230 6921
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 6919 8747
imp 8748 89
imp 8588 8749
imp 1208 8750
all 8751
spec 8752 5 1723
spec 8742 1 8753
mp 958 8754 1723
* 251 1144
s 8756
= 7 8757
imp 8758 89
all 8759
imp 8760 89
* 1 8757
+ 8762 5
= 1631 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 8761 8768
imp 8769 89
imp 8770 8733
imp 8726 8771
imp 6975 8588
imp 1208 8773
all 8774
spec 8775 5 1723
spec 8772 1 8776
mp 958 8777 1723
mp 6928 8778 1723
mp 8249 8755 8779
intro 8780
= 25 475
imp 8782 89
all 8783
imp 8784 89
spec 7093 230 7094
spec 7100 230 7101
mp 480 8787 1723
mp 8785 8786 8788
mp 8722 8789 1723
mp 958 8781 8790
mp 8137 1723 8791
intro 8792
* 6 481
s 8794
= 174 8795
imp 8796 89
all 8797
imp 8798 89
* 1 8795
+ 8800 17
= 132 8801
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
imp 8799 8806
imp 8807 89
subst 2765 5 230 1723 3020
* 476 530
s 8810
= 7 8811
imp 8812 89
all 8813
imp 8814 89
* 1 8811
+ 8816 5
= 1144 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8815 8822
imp 8823 89
* 1090 481
s 8825
= 7 8826
imp 8827 89
all 8828
imp 8829 89
* 1 8826
+ 8831 5
= 132 8832
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 8830 8837
imp 8838 89
= 229 8811
imp 8840 89
all 8841
imp 8842 89
+ 8816 132
= 1144 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8843 8849
imp 8850 89
* 1090 1144
s 8852
= 5293 8853
imp 8854 89
all 8855
imp 8856 89
* 1 8853
+ 8858 230
= 1631 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8857 8864
imp 8865 89
= 7 8853
imp 8867 89
all 8868
imp 8869 89
+ 8858 5
= 1631 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8870 8876
imp 8877 89
imp 8878 3777
imp 8866 8879
* 2725 1631
s 8881
= 174 8882
imp 8883 89
all 8884
imp 8885 89
* 1 8882
+ 8887 17
= 1691 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8886 8893
imp 8894 89
= 7 8882
imp 8896 89
all 8897
imp 8898 89
+ 8887 5
= 1691 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8899 8905
imp 8906 89
imp 8907 109
imp 8895 8908
all 8909
* 251 1691
s 8911
= 174 8912
imp 8913 89
all 8914
imp 8915 89
* 1 8912
+ 8917 17
= 2952 8918
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
imp 8916 8923
imp 8924 89
= 7 8912
imp 8926 89
all 8927
imp 8928 89
+ 8917 5
= 2952 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
imp 8937 109
imp 8925 8938
all 8939
all 8940
= 4765 319
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 317 8946
imp 8947 89
= 4765 331
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 330 8953
imp 8954 89
imp 8955 109
imp 8948 8956
all 8957
all 8958
all 8959
spec 344 530 1723
spec 8960 481 8961
spec 8941 230 8962
spec 8910 117 8963
spec 8880 1 8964
mp 8851 8965 1723
mp 8824 8966 1723
subst 8839 117 1 8967 1723
intro 8968
* 6 1144
s 8970
= 174 8971
imp 8972 89
all 8973
imp 8974 89
* 1 8971
+ 8976 17
= 1631 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
imp 8975 8982
imp 8983 89
= 1 475
refl 230
law 8986
subst 8985 230 5 8809 8987
subst 8984 5 230 8988 1723
mp 8824 8969 8989
subst 8808 230 5 8809 8990
mp 8137 1723 8991
intro 8992
mp 8722 8793 8993
intro 8994
dne 8995
intro 8996
intro 8997
gen 8998
gen 8999
mp 8493 8720 9000
intro 9001
intro 9002
mp 8513 1723 1723
intro 9004
intro 9005
mp 8515 1723 9006
intro 9007
dne 9008
mp 8513 9003 9009
intro 9010
mp 8509 1723 1723
intro 9012
intro 9013
mp 8515 1723 9014
intro 9015
dne 9016
mp 8509 9011 9017
intro 9018
mp 8516 9019 1723
mp 8719 1723 9020
intro 9021
gen 9022
mp 8518 8712 9023
intro 9024
dne 9025
mp 8496 1723 9026
intro 9027
gen 9028
mp 8472 8489 9029
intro 9030
dne 9031
mp 8470 1723 9032
intro 9033
gen 9034
mp 8375 8459 9035
intro 9036
dne 9037
intro 9038
= 25 173
imp 9040 89
all 9041
imp 9042 89
imp 191 113
imp 9043 9044
spec 129 198 5915
spec 9045 17 9046
mp 107 9047 6001
mp 794 9048 1723
mp 702 9039 9049
intro 9050
intro 9051
gen 9052
mp 8399 8458 9053
mp 8378 8386 9054
intro 9055
intro 9056
intro 9057
gen 9058
gen 9059
gen 9060
gen 9061
mp 940 8365 9062
intro 9063
mp 294 1723 1723
intro 9065
intro 9066
mp 296 1723 9067
intro 9068
dne 9069
+ 5 289
= 9071 132
spec 8650 289 1723
* 5 313
+ 17 9074
= 9075 1
= 1 230
refl 132
law 9078
subst 9077 132 290 1723 9079
spec 2150 289 2151
subst 9076 290 132 9080 9081
mp 9072 9073 9082
intro 9083
mp 8652 1723 9084
intro 9085
gen 9086
mp 293 9070 9087
intro 9088
dne 9089
intro 9090
gen 9091
gen 9092
gen 9093
gen 9094
mp 907 9064 9095
intro 9096
= 7 132
imp 9098 89
all 9099
imp 9100 89
* 6 230
s 9102
* 9103 1
* 2004 17
s 9105
= 9104 9106
imp 9107 89
all 9108
imp 9109 89
imp 9101 9110
all 9111
imp 9112 89
all 9113
imp 209 577
imp 667 9115
all 9116
* 6 475
s 9118
* 9119 1
* 6824 17
s 9121
= 9120 9122
imp 9123 89
all 9124
imp 9125 89
imp 794 9126
all 9127
imp 9128 89
all 9129
imp 9130 89
imp 9117 9131
imp 743 9132
spec 811 17 1723
spec 9133 5 9134
mp 849 9135 1723
mp 852 9136 1723
= 419 2004
imp 9138 89
all 9139
imp 9140 89
+ 8501 117
= 5 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9141 9147
imp 9148 89
imp 973 8137
imp 958 9150
all 9151
all 9152
imp 9153 89
imp 9149 9154
imp 9155 89
imp 9156 89
all 9157
imp 9158 89
* 313 5
s 9160
* 312 230
+ 9162 17
* 9161 9163
+ 230 9164
= 9165 319
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
imp 317 9170
imp 9171 89
* 8527 117
s 9173
* 8526 366
+ 9175 132
* 9174 9176
+ 366 9177
= 9178 871
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 869 9183
imp 9184 89
imp 878 9185
imp 863 9186
all 9187
all 9188
imp 9189 89
imp 9172 9190
imp 9191 89
s 298
* 283 132
+ 9194 5
* 9193 9195
+ 132 9196
spec 9157 9197 1723
= 25 312
imp 9199 89
all 9200
imp 9201 89
imp 126 7099
spec 180 5 1723
spec 9203 283 9204
= 133 312
imp 9206 89
all 9207
imp 9208 89
= 25 132
imp 9210 89
all 9211
imp 9212 89
= 118 230
imp 9214 89
all 9215
imp 9216 89
imp 3756 126
imp 9217 9218
all 4543
spec 130 5 1723
spec 9220 117 9221
spec 9219 283 9222
mp 9213 9223 1723
+ 6694 1
= 9225 312
imp 9226 89
all 9227
imp 9228 89
= 133 6694
imp 9230 89
all 9231
imp 9232 89
* 51 230
= 3066 9234
imp 9235 89
all 9236
imp 9237 89
+ 9234 1
= 9239 5
imp 9240 89
all 9241
imp 9242 89
imp 9243 3756
imp 9238 9244
spec 5996 2050 5997
spec 9245 283 9246
= 117 2050
spec 3778 2050 3779
= 1 6694
spec 56 117 1723
refl 2050
law 9252
subst 9250 2050 117 9251 9253
mp 9248 9249 9254
mp 9233 9247 9255
= 346 251
imp 9257 89
all 9258
imp 9259 89
= 346 228
imp 9261 89
all 9262
imp 9263 89
= 9239 236
imp 9265 89
all 9266
imp 9267 89
imp 3756 9268
imp 9264 9269
= 346 231
imp 9271 89
all 9272
imp 9273 89
+ 2048 1
= 9275 547
imp 9276 89
all 9277
imp 9278 89
imp 113 9279
imp 9274 9280
all 9281
= 9275 153
imp 9283 89
all 9284
imp 9285 89
imp 113 9286
imp 849 9287
all 9288
all 9289
spec 162 51 1723
spec 9290 173 9291
spec 9282 117 9292
spec 9270 117 9293
spec 450 17 1723
mp 9260 9294 9295
mp 5926 9296 5960
mp 9229 9256 9297
mp 9209 9224 9298
mp 9202 9205 9299
mp 317 1723 9300
* 1 9195
+ 9302 132
* 9303 284
+ 9304 5
= 9197 9305
spec 9167 9303 1723
s 826
* 9308 9163
+ 230 9309
* 1 9163
+ 9311 230
* 9312 313
+ 9313 17
= 9310 9314
* 2004 1
s 9316
* 2003 475
+ 9318 5
* 9317 9319
+ 475 9320
* 1 9319
+ 9322 475
* 9323 2004
+ 9324 5
= 9321 9325
all 9326
* 8527 1
s 9328
* 8526 17
+ 9330 5
* 9329 9331
+ 17 9332
* 1 9331
+ 9334 17
* 9335 8527
+ 9336 5
= 9333 9337
all 9338
all 9339
spec 824 283 1723
spec 9340 132 9341
spec 9327 5 9342
spec 9315 1 9343
mp 9306 9307 9344
intro 9345
mp 9169 9301 9346
intro 9347
mp 9172 1723 9348
* 865 1
= 9350 9177
imp 9351 89
all 9352
imp 9353 89
* 7642 1
= 9355 5
imp 9356 89
all 9357
imp 9358 89
+ 481 5
= 9360 7679
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 7678 9365
imp 9366 89
imp 9359 9367
imp 7686 9368
+ 9318 117
* 9106 9370
= 174 7688
imp 9372 89
all 9373
imp 9374 89
+ 7693 17
= 530 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9375 9381
imp 9382 89
* 7688 1
= 9384 5
imp 9385 89
all 9386
imp 9387 89
+ 530 5
= 9389 9376
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9375 9394
imp 9395 89
imp 9388 9396
imp 9383 9397
all 9398
= 174 8257
imp 9400 89
all 9401
imp 9402 89
+ 8262 17
= 1144 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9403 9409
imp 9410 89
* 8257 1
= 9412 5
imp 9413 89
all 9414
imp 9415 89
+ 1144 5
= 9417 9404
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9403 9422
imp 9423 89
imp 9416 9424
imp 9411 9425
all 9426
all 9427
= 1631 319
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
imp 317 9433
imp 9434 89
+ 1631 5
= 9436 319
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 317 9441
imp 9442 89
imp 830 9443
imp 9435 9444
all 9445
all 9446
all 9447
spec 844 475 1723
spec 9448 230 9449
spec 9428 5 9450
spec 9399 1 9451
spec 9369 9371 9452
mp 878 9453 1723
= 9350 9174
imp 9455 89
all 9456
imp 9457 89
* 476 366
s 9459
* 9460 132
s 9461
= 9355 9462
imp 9463 89
all 9464
imp 9465 89
* 9462 5
= 9355 9467
imp 9468 89
all 9469
imp 9470 89
imp 9466 9471
= 9384 17
imp 9473 89
all 9474
imp 9475 89
= 9384 69
imp 9477 89
all 9478
imp 9479 89
imp 9476 9480
all 9481
spec 687 9103 1723
spec 9482 9106 9483
spec 9472 9370 9484
= 7 475
imp 9486 89
all 9487
imp 9488 89
* 6 366
s 9490
* 9491 1
= 9492 9462
imp 9493 89
all 9494
imp 9495 89
imp 9489 9496
spec 9497 5 1723
mp 863 9498 1723
mp 9458 9485 9499
mp 9354 9454 9500
intro 9501
intro 9502
gen 9503
gen 9504
mp 9189 9349 9505
intro 9506
mp 9192 9198 9507
intro 9508
mp 9159 1723 9509
intro 9510
gen 9511
mp 9114 9137 9512
intro 9513
dne 9514
intro 9515
intro 9516
intro 9517
gen 9518
gen 9519
gen 9520
gen 9521
mp 902 9097 9522
intro 9523
mp 317 1723 1723
intro 9525
intro 9526
mp 325 1723 9527
intro 9528
dne 9529
mp 317 1723 9530
mp 323 1723 1723
intro 9532
intro 9533
mp 325 1723 9534
intro 9535
dne 9536
= 5933 9142
imp 9538 89
all 9539
imp 9540 89
= 9316 17
imp 9542 89
all 9543
+ 8532 132
= 2734 9545
imp 9546 89
all 9547
imp 9548 89
* 8 2004
+ 9550 117
= 5933 9551
spec 9547 8 1723
* 18 8527
+ 9554 132
= 2044 9555
* 5 2004
+ 9557 117
= 1 366
refl 475
law 9560
subst 9559 475 9558 1723 9561
* 17 8527
+ 9563 132
+ 9564 1
= 9565 9555
* 8527 5
= 1 9567
refl 9316
law 9569
subst 9568 9316 17 1723 9570
subst 3646 17 9316 9571 3648
+ 9564 9567
= 9573 1
* 132 230
* 1 9575
* 1 230
* 5 9575
* 5 230
+ 9579 117
+ 9578 9580
+ 5 9581
+ 9577 9582
+ 9576 9583
+ 1 9584
= 1 9555
= 9555 1
+ 9578 9579
+ 5 9588
+ 9577 9589
+ 9576 9590
+ 1 9591
+ 9592 117
* 5 5019
* 5 475
* 17 5019
* 17 475
+ 9596 9597
+ 17 9598
+ 9595 9599
+ 9594 9600
+ 5 9601
+ 9602 132
= 9603 1
+ 9591 117
+ 1 9605
+ 9601 132
+ 5 9607
= 9608 8
= 9607 1
+ 9590 117
+ 9576 9611
+ 9600 132
+ 9594 9613
+ 9594 1
= 9614 9615
= 9613 1
+ 9589 117
+ 9577 9618
+ 9599 132
+ 9595 9620
+ 9595 1
= 9621 9622
= 9620 1
+ 9588 117
+ 5 9625
+ 9598 132
+ 17 9627
= 9628 25
+ 9598 1
+ 9597 1
+ 9596 9631
= 9630 9632
* 475 366
* 117 9634
+ 9635 5
+ 9636 1
+ 9635 8
= 9637 9638
all 9639
spec 23 9578 1723
spec 9640 9579 9641
spec 9633 117 9642
refl 9626
law 9644
subst 9629 9625 9581 9643 9645
+ 9599 1
+ 17 9630
= 9647 9648
+ 117 8
= 164 9650
all 9651
spec 23 5 1723
spec 9652 9588 9653
spec 9649 117 9654
subst 9624 9626 9582 9646 9655
refl 9619
law 9657
subst 9623 9618 9582 9656 9658
+ 9600 1
+ 9595 9647
= 9660 9661
* 17 366
+ 9663 5
+ 9664 1
+ 9663 8
= 9665 9666
all 9667
spec 23 9577 1723
spec 9668 9589 9669
spec 9662 117 9670
subst 9617 9619 9583 9659 9671
refl 9612
law 9673
subst 9616 9611 9583 9672 9674
+ 9601 1
+ 9594 9660
= 9676 9677
* 17 9634
+ 9679 5
+ 9680 1
+ 9679 8
= 9681 9682
all 9683
spec 23 9576 1723
spec 9684 9590 9685
spec 9678 117 9686
subst 9610 9612 9584 9675 9687
refl 9606
law 9689
subst 9609 9605 9584 9688 9690
+ 9602 1
+ 5 9676
= 9692 9693
spec 22 9591 3427
spec 9694 117 9695
subst 9604 9606 9585 9691 9696
= 9555 3383
= 9554 1
+ 9575 230
+ 51 9700
* 13 9701
+ 5 17
+ 5019 475
+ 51 9704
* 9703 9705
= 9706 1
+ 9576 9577
+ 1 9708
+ 9709 9589
+ 9594 9595
+ 5 9711
+ 9712 9599
= 9713 1
+ 9708 9589
+ 1 9715
+ 9711 9599
+ 5 9717
= 9718 8
+ 9711 1
+ 9594 9622
= 9720 9721
spec 9684 9577 9685
spec 9722 9589 9723
refl 9716
law 9725
subst 9719 9715 9591 9724 9726
+ 9712 1
+ 5 9720
= 9728 9729
spec 22 9708 3427
spec 9730 9589 9731
subst 9714 9716 9592 9727 9732
* 1 9701
* 5 9701
+ 9734 9735
* 5 9705
* 17 9705
+ 9737 9738
= 9739 1
+ 9709 9735
+ 9712 9738
= 9742 9728
= 9738 1
* 5 51
* 5 9700
+ 9745 9746
* 17 51
* 17 9704
+ 9748 9749
= 9750 1
+ 5 9746
+ 17 9749
= 9753 25
+ 5019 1
* 17 9755
+ 9596 70
= 9756 9757
* 117 8
+ 153 676
= 9759 9760
all 9761
spec 74 5 1723
spec 9762 9575 9763
spec 9758 230 9764
refl 9752
law 9766
subst 9754 9746 9588 9765 9767
+ 1 9749
= 9750 9769
spec 53 5 1723
refl 9747
law 9772
subst 9770 9745 5 9771 9773
subst 9751 9752 9589 9768 9774
* 17 346
+ 9748 70
= 9776 9777
spec 9762 51 9763
spec 9778 9700 9779
subst 9744 9747 9589 9775 9780
refl 9741
law 9782
subst 9743 9735 9589 9781 9783
+ 1 9738
= 9739 9785
= 9737 1
* 1 9700
+ 52 9788
* 5 9704
+ 9745 9790
= 9791 1
+ 1 9788
+ 5 9790
= 9794 8
* 5 9755
+ 9594 59
= 9796 9797
spec 74 1 1723
spec 73 9575 9799
spec 9798 230 9800
refl 9793
law 9802
subst 9795 9788 9708 9801 9803
+ 1 9790
= 9791 9805
spec 53 1 1723
refl 9789
law 9808
subst 9806 52 1 9807 9809
subst 9792 9793 9709 9804 9810
* 5 346
+ 9745 59
= 9812 9813
spec 73 51 9799
spec 9814 9700 9815
subst 9787 9789 9709 9811 9816
refl 9736
law 9818
subst 9786 9734 9709 9817 9819
subst 9740 9741 9710 9784 9820
* 9703 1
+ 59 70
= 9822 9823
spec 80 1 1723
spec 79 5 9825
spec 9824 9701 9826
subst 9707 9736 9710 9821 9827
subst 9707 9710 9592 9733 9828
* 13 2004
* 9703 8527
= 9831 9822
= 8527 1
+ 9700 51
+ 9704 51
= 9835 1
+ 51 230
+ 9575 9837
+ 5019 346
+ 51 9755
= 9839 9840
+ 9634 8
+ 9634 1
+ 5 9843
= 9842 9844
all 9845
spec 34 9575 1723
spec 9846 51 9847
spec 9841 230 9848
+ 9575 3129
+ 475 51
+ 5019 9851
= 9852 9755
+ 1 475
= 3078 9854
spec 15 230 1723
spec 9855 51 9856
refl 9850
law 9858
subst 9853 3129 9837 9857 9859
+ 9704 1
+ 5019 3078
= 9861 9862
+ 9634 5
+ 9864 1
= 9865 9842
all 9866
spec 23 9575 1723
spec 9867 230 9868
spec 9863 51 9869
subst 9836 9850 9838 9860 9870
subst 9836 9838 9701 9849 9871
s 9700
= 1 9835
+ 9700 0
s 9875
+ 9704 0
s 9877
= 9878 198
add0 9700
law 9880
refl 9876
law 9882
subst 9879 9875 9700 9881 9883
addS 9700 0
law 9885
subst 9836 9876 9873 9884 9886
refl 9834
law 9888
subst 9874 9834 9873 9887 9889
= 8527 198
= 8526 1
* 3115 230
* 9837 475
= 9894 1
+ 230 9575
spec 9855 9575 9856
+ 9234 9575
* 51 475
+ 9899 5019
+ 1 5019
= 9900 9901
spec 56 230 1723
refl 9898
law 9904
subst 9902 9234 230 9903 9905
* 9837 1
+ 55 3630
= 9907 9908
spec 2061 132 2062
spec 9909 230 9910
subst 9895 9898 9896 9906 9911
subst 9895 9896 9700 9897 9912
* 1 475
= 8526 9914
= 231 1
= 1 3129
= 3129 1
+ 132 0
s 9919
= 2425 198
add0 132
law 9922
refl 9920
law 9924
subst 9921 9919 132 9923 9925
addS 132 0
law 9927
subst 9918 9920 228 9926 9928
refl 3127
law 9930
subst 9917 3127 228 9929 9931
subst 9916 3127 3115 3132 9932
refl 2003
law 9934
subst 9915 228 3115 9933 9935
subst 9892 9893 9700 9913 9936
refl 2004
law 9938
subst 9891 2003 9700 9937 9939
subst 9833 9873 9834 9890 9940
subst 9833 9834 9701 9872 9941
refl 9830
law 9943
subst 9832 2004 9701 9942 9944
= 9554 8532
spec 2150 1 2151
refl 9550
law 9948
subst 9946 8 13 9947 9949
subst 9699 9830 9702 9945 9950
subst 9699 9702 9592 9829 9951
refl 9551
law 9953
subst 9698 9550 9592 9952 9954
subst 9587 9593 9585 9697 9955
subst 9586 9551 9585 9956 9954
+ 9582 9709
+ 9597 132
+ 9596 9959
+ 17 9960
+ 9961 9712
= 9962 1
+ 9577 9581
+ 9576 9964
+ 1 9965
+ 5 9966
+ 9595 9960
+ 9594 9968
+ 5 9969
+ 17 9970
= 9971 1
+ 5 9965
+ 1 9973
+ 17 9969
+ 5 9975
= 9976 8
= 9975 1
+ 5 9964
+ 9576 9979
+ 17 9968
+ 9594 9981
= 9982 9615
+ 17 9622
+ 9595 25
= 9984 9985
+ 5 118
= 9650 9987
all 9988
spec 34 5 1723
spec 9989 9577 9990
spec 9986 9581 9991
refl 9980
law 9993
subst 9983 9979 9583 9992 9994
+ 17 9615
+ 9594 25
= 9996 9997
spec 9989 9576 9990
spec 9998 9964 9999
subst 9978 9980 9584 9995 10000
refl 9974
law 10002
subst 9977 9973 9584 10001 10003
spec 9989 1 9990
spec 32 9965 10005
subst 9972 9974 9585 10004 10006
+ 9581 9709
+ 5 10008
+ 9960 9712
+ 17 10010
= 10011 25
= 10010 1
+ 9577 9580
+ 9576 10014
+ 1 10015
+ 9578 10016
+ 9595 9959
+ 9594 10018
+ 5 10019
+ 9596 10020
= 10021 1
+ 9578 10015
+ 1 10023
+ 9596 10019
+ 5 10025
= 10026 8
= 10025 1
+ 9578 10014
+ 9576 10029
+ 9596 10018
+ 9594 10031
= 10032 9615
+ 9596 9622
+ 9596 1
+ 9595 10035
= 10034 10036
+ 9635 1
+ 5 10038
= 9638 10039
all 10040
spec 34 9578 1723
spec 10041 9577 10042
spec 10037 9580 10043
refl 10030
law 10045
subst 10033 10029 9964 10044 10046
+ 9596 9615
+ 9594 10035
= 10048 10049
spec 10041 9576 10042
spec 10050 10014 10051
subst 10028 10030 9965 10047 10052
refl 10024
law 10054
subst 10027 10023 9965 10053 10055
+ 9596 8
+ 5 10035
= 10057 10058
spec 10041 1 10042
spec 10059 10015 10060
subst 10022 10024 9966 10056 10061
+ 9580 9709
+ 9578 10063
+ 9959 9712
+ 9596 10065
= 10066 10035
= 10065 1
+ 9577 117
+ 9576 10069
+ 1 10070
+ 9579 10071
+ 9595 132
+ 9594 10073
+ 5 10074
+ 9597 10075
= 10076 1
+ 9579 10070
+ 1 10078
+ 9597 10074
+ 5 10080
= 10081 8
= 10080 1
+ 9579 10069
+ 9576 10084
+ 9597 10073
+ 9594 10086
= 10087 9615
+ 9597 9622
+ 9595 9631
= 10089 10090
+ 1817 8
+ 1817 1
+ 5 10093
= 10092 10094
all 10095
spec 34 9579 1723
spec 10096 9577 10097
spec 10091 117 10098
refl 10085
law 10100
subst 10088 10084 10014 10099 10101
+ 9597 9615
+ 9594 9631
= 10103 10104
spec 10096 9576 10097
spec 10105 10069 10106
subst 10083 10085 10015 10102 10107
refl 10079
law 10109
subst 10082 10078 10015 10108 10110
+ 9597 8
+ 5 9631
= 10112 10113
spec 10096 1 10097
spec 10114 10070 10115
subst 10077 10079 10016 10111 10116
+ 117 9709
+ 9579 10118
+ 132 9712
+ 9597 10120
= 10121 9631
= 10120 1
+ 117 9708
+ 1 10124
+ 132 9711
+ 5 10126
= 10127 8
= 10126 1
+ 117 9577
+ 9576 10130
+ 132 9595
+ 9594 10132
= 10133 9615
spec 3384 9577 3385
refl 10131
law 10136
subst 10134 10130 10069 10135 10137
+ 132 9615
+ 9594 133
= 10139 10140
spec 3396 9576 3397
spec 10141 9577 10142
subst 10129 10131 10070 10138 10143
refl 10125
law 10145
subst 10128 10124 10070 10144 10146
spec 3396 1 3397
spec 3122 9708 10148
subst 10123 10125 10071 10147 10149
refl 10119
law 10151
subst 10122 10118 10071 10150 10152
+ 9959 1
+ 9597 133
= 10154 10155
+ 1817 5
+ 10157 1
= 10158 10092
all 10159
spec 23 9579 1723
spec 10160 117 10161
spec 10156 9709 10162
subst 10068 10119 10072 10153 10163
subst 10068 10072 10016 10117 10164
refl 10064
law 10166
subst 10067 10063 10016 10165 10167
+ 9960 1
+ 9596 10154
= 10169 10170
spec 9640 9580 9641
spec 10171 9709 10172
subst 10013 10064 10017 10168 10173
subst 10013 10017 9966 10062 10174
refl 10009
law 10176
subst 10012 10008 9966 10175 10177
+ 9961 1
+ 17 10169
= 10179 10180
spec 9652 9581 9653
spec 10181 9709 10182
subst 9963 10009 9967 10178 10183
subst 9963 9967 9585 10007 10184
+ 9582 9316
+ 9961 9567
= 10187 10179
= 9567 1
* 9701 1
* 9705 5
= 10191 1
* 9700 1
+ 55 10193
* 9704 5
+ 347 10195
= 10196 1
+ 1 10193
+ 5 10195
= 10199 8
= 10195 1
* 9575 1
+ 10202 3630
* 5019 5
+ 10204 3875
= 10205 1
+ 9576 3630
+ 9594 3875
= 10208 9615
= 3641 9914
spec 66 230 1723
spec 10210 1 10211
refl 10207
law 10213
subst 10209 3630 9577 10212 10214
= 10205 3942
= 10204 1
* 132 9577
* 230 9595
= 10219 1
* 1 132
* 10221 230
* 9579 1
* 5 3630
= 10223 10224
spec 86 1 1723
spec 85 132 10226
spec 10225 230 10227
* 3622 230
* 3793 475
= 10230 9914
= 3630 9577
spec 66 132 1723
spec 10232 1 10233
refl 10229
law 10235
subst 10231 3622 10221 10234 10236
= 1 10230
* 3793 1
* 230 59
= 10239 10240
spec 5143 1 5144
spec 10241 230 10242
subst 10238 10229 10218 10243 10236
subst 10220 10229 10222 10237 10244
subst 10220 10222 9576 10228 10245
* 132 3630
* 230 3875
= 10248 3630
refl 10247
law 10250
subst 10249 3630 9577 10212 10251
* 5019 1
* 230 3641
= 10253 10254
spec 5143 230 5144
spec 10255 1 10256
subst 10217 10247 10218 10252 10257
subst 10217 10218 9576 10246 10258
refl 10203
law 10260
subst 10216 10202 9576 10259 10261
subst 10206 10207 9708 10215 10262
* 9704 1
+ 10253 3641
= 10264 10265
* 9864 1
* 9634 1
+ 10268 59
= 10267 10269
all 10270
spec 80 9575 1723
spec 10271 230 10272
spec 10266 1 10273
subst 10201 10203 9708 10263 10274
refl 10198
law 10276
subst 10200 10193 9708 10275 10277
+ 1 10195
= 10196 10279
spec 56 1 1723
refl 10194
law 10282
subst 10280 55 1 10281 10283
subst 10197 10198 9709 10278 10284
* 9705 1
+ 55 10264
= 10286 10287
spec 2061 9700 2062
spec 10288 1 10289
subst 10192 10194 9709 10285 10290
= 9567 64
subst 10292 2004 9701 9942 9570
subst 10189 10190 9709 10291 10293
refl 10186
law 10295
subst 10188 9316 9709 10294 10296
+ 1 9567
= 9573 10298
= 9564 1
= 9564 3383
= 9563 1
= 9563 70
refl 9557
law 10304
subst 10303 2004 9701 9942 10305
subst 10302 9735 9589 9781 10306
refl 9558
law 10308
subst 10301 9557 9589 10307 10309
subst 10300 9618 9582 9656 10310
+ 9558 9316
refl 10312
law 10313
subst 10299 9558 9582 10311 10314
subst 9574 10186 9958 10297 10315
subst 9574 9958 9585 10185 10316
subst 9574 9585 9551 9957 10317
subst 9566 9316 17 9572 10318
subst 9556 9558 475 9562 10319
mp 9552 9553 10320
intro 10321
mp 9549 1723 10322
intro 10323
gen 10324
mp 9544 1723 10325
intro 10326
dne 10327
mp 9541 1723 10328
intro 10329
gen 10330
mp 322 9537 10331
intro 10332
dne 10333
mp 835 9531 10334
intro 10335
intro 10336
intro 10337
gen 10338
gen 10339
gen 10340
gen 10341
gen 10342
mp 845 9524 10343
intro 10344
+ 4489 17
* 941 10346
+ 117 10347
= 10348 1
* 1 2033
* 17 117
* 1 10351
* 117 117
* 17 10353
* 1 10354
+ 17 10351
+ 5 10356
+ 10355 10357
+ 10352 10358
+ 10350 10359
+ 64 10360
* 5 10346
+ 10362 117
* 10363 228
+ 10364 17
= 1 10365
= 10365 1
+ 10355 10356
+ 10352 10368
+ 10350 10369
+ 64 10370
+ 10371 5
* 17 132
* 5 10373
* 5 1425
* 132 132
* 117 10376
* 5 10377
+ 117 1425
+ 10378 10379
+ 10375 10380
+ 10374 10381
+ 2140 10382
+ 10383 17
= 10384 1
+ 10370 5
+ 64 10386
+ 10382 17
+ 2140 10388
+ 2140 1
= 10389 10390
= 10388 1
+ 10369 5
+ 10350 10393
+ 10381 17
+ 10374 10395
+ 10374 1
= 10396 10397
= 10395 1
+ 10368 5
+ 10352 10400
+ 10380 17
+ 10375 10402
+ 10375 1
= 10403 10404
= 10402 1
+ 10356 5
+ 10355 10407
+ 10379 17
+ 10378 10409
+ 10378 1
= 10410 10411
= 10409 1
+ 5 10351
+ 17 10414
+ 117 25
+ 17 118
= 10416 10417
spec 3123 5 3124
spec 10418 10351 10419
+ 10351 5
+ 17 10421
+ 1425 17
+ 117 10423
= 10424 118
+ 1425 1
+ 1 1425
= 10426 10427
spec 15 10351 1723
spec 10428 5 10429
refl 10422
law 10431
subst 10425 10421 10414 10430 10432
+ 10379 1
+ 117 10426
= 10434 10435
spec 3142 10351 3143
spec 10436 5 10437
subst 10413 10422 10415 10433 10438
subst 10413 10415 10357 10420 10439
refl 10408
law 10441
subst 10412 10407 10357 10440 10442
+ 10380 1
+ 10378 10434
= 10444 10445
* 230 230
* 132 10447
* 17 10448
+ 10449 5
+ 10450 1
+ 10449 8
= 10451 10452
all 10453
spec 23 10355 1723
spec 10454 10356 10455
spec 10446 5 10456
subst 10406 10408 10358 10443 10457
refl 10401
law 10459
subst 10405 10400 10358 10458 10460
+ 10381 1
+ 10375 10444
= 10462 10463
* 17 9575
+ 10465 5
+ 10466 1
+ 10465 8
= 10467 10468
all 10469
spec 23 10352 1723
spec 10470 10368 10471
spec 10464 5 10472
subst 10399 10401 10359 10461 10473
refl 10394
law 10475
subst 10398 10393 10359 10474 10476
+ 10382 1
+ 10374 10462
= 10478 10479
* 17 1428
+ 10481 5
+ 10482 1
+ 10481 8
= 10483 10484
all 10485
spec 23 10350 1723
spec 10486 10369 10487
spec 10480 5 10488
subst 10392 10394 10360 10477 10489
refl 10387
law 10491
subst 10391 10386 10360 10490 10492
+ 10383 1
+ 2140 10478
= 10494 10495
+ 10421 1
+ 10351 8
= 10497 10498
all 10499
spec 23 64 1723
spec 10500 10370 10501
spec 10496 5 10502
subst 10385 10387 10361 10493 10503
= 10365 42
= 10364 1
+ 10352 17
+ 64 10507
* 10508 3060
+ 10375 117
+ 2140 10510
* 10511 3115
= 10512 1
+ 64 10350
+ 10514 10369
+ 2140 10374
+ 10516 1
+ 2140 10397
= 10517 10518
spec 10500 10350 10501
spec 10519 10369 10520
* 64 3060
* 10507 3060
+ 10522 10523
* 2140 3115
* 10510 3115
+ 10525 10526
= 10527 1
+ 10514 10523
+ 10516 10526
= 10530 10517
= 10526 1
+ 10352 10355
+ 10533 10356
+ 10375 10378
+ 10535 1
+ 10375 10411
= 10536 10537
spec 10470 10355 10471
spec 10538 10356 10539
* 10352 3060
* 17 3060
+ 10541 10542
* 10375 3115
* 117 3115
+ 10544 10545
= 10546 1
+ 10533 10542
+ 10535 10545
= 10549 10536
= 10545 1
+ 9748 10351
* 117 51
+ 10553 1425
= 10554 10427
spec 53 17 1723
refl 10552
law 10557
subst 10555 9748 17 10556 10558
* 117 346
+ 10553 676
= 10560 10561
= 4037 4042
all 10563
spec 74 17 1723
spec 10564 51 10565
spec 10562 117 10566
subst 10551 10552 10356 10559 10567
refl 10548
law 10569
subst 10550 10542 10356 10568 10570
+ 1 10545
= 10546 10572
= 10544 1
* 10352 51
* 10352 117
+ 10575 10576
* 10375 51
* 10375 132
+ 10578 10579
= 10580 1
+ 10352 10576
+ 10375 10579
= 10583 10404
= 10579 1
* 10351 117
* 1 10586
* 1425 132
* 5 10588
= 10589 59
* 1425 1
* 117 3622
= 10591 10592
= 5128 5123
all 10594
spec 86 17 1723
spec 10595 117 10596
spec 10593 117 10597
refl 10587
law 10599
subst 10590 10586 10354 10598 10600
* 10375 1
* 5 10591
= 10602 10603
spec 85 10351 10226
spec 10604 117 10605
subst 10585 10587 10355 10601 10606
refl 10582
law 10608
subst 10584 10576 10355 10607 10609
+ 1 10579
= 10580 10611
spec 53 10352 1723
refl 10577
law 10614
subst 10612 10575 10352 10613 10615
subst 10581 10582 10533 10610 10616
* 10375 346
+ 10578 10602
= 10618 10619
* 10465 8
* 10465 5
* 10465 1
+ 10622 10623
= 10621 10624
all 10625
spec 74 10352 1723
spec 10626 51 10627
spec 10620 117 10628
subst 10574 10577 10533 10617 10629
refl 10543
law 10631
subst 10573 10541 10533 10630 10632
subst 10547 10548 10534 10571 10633
* 10510 1
+ 10602 676
= 10635 10636
* 10466 1
+ 10623 59
= 10638 10639
all 10640
spec 80 10352 1723
spec 10641 17 10642
spec 10637 3060 10643
subst 10532 10543 10534 10634 10644
subst 10532 10534 10369 10540 10645
refl 10529
law 10647
subst 10531 10523 10369 10646 10648
+ 1 10526
= 10527 10650
= 10525 1
* 64 51
* 64 117
+ 10653 10654
* 2140 51
* 2140 132
+ 10656 10657
= 10658 1
+ 64 10654
+ 2140 10657
= 10661 10390
* 2140 1
* 5 70
= 10663 10664
spec 85 5 10226
spec 10665 117 10666
refl 10660
law 10668
subst 10662 10654 10350 10667 10669
+ 1 10657
= 10658 10671
spec 53 64 1723
refl 10655
law 10674
subst 10672 10653 64 10673 10675
subst 10659 10660 10514 10670 10676
* 2140 346
+ 10656 10663
= 10678 10679
* 10351 8
* 10351 5
* 10351 1
+ 10682 10683
= 10681 10684
all 10685
spec 74 64 1723
spec 10686 51 10687
spec 10680 117 10688
subst 10652 10655 10514 10677 10689
refl 10524
law 10691
subst 10651 10522 10514 10690 10692
subst 10528 10529 10515 10649 10693
* 10511 1
+ 10663 10635
= 10695 10696
* 10421 1
+ 10683 59
= 10698 10699
all 10700
spec 80 64 1723
spec 10701 10507 10702
spec 10697 3060 10703
subst 10513 10524 10515 10694 10704
subst 10513 10515 10371 10521 10705
* 10508 251
* 10511 228
= 10708 10695
= 228 1
= 1 3127
= 3127 1
= 9920 198
add0 117
law 10714
refl 3094
law 10716
subst 10713 2621 117 10715 10717
addS 117 0
law 10719
subst 10712 3094 251 10718 10720
refl 3090
law 10722
subst 10711 3090 251 10721 10723
subst 10710 3090 3060 3421 10724
refl 10707
law 10726
subst 10709 251 3060 10725 10727
* 1 228
= 10364 10729
= 10363 1
+ 64 10352
+ 10732 17
+ 2140 10375
+ 10734 1
+ 2140 10404
= 10735 10736
spec 10500 10352 10501
spec 10737 17 10738
= 10363 2044
= 10362 1
* 1 10414
* 5 25
+ 2140 59
= 10743 10744
spec 73 5 9799
spec 10745 10351 10746
= 10362 59
= 10346 1
= 10346 42
= 3622 10221
spec 66 117 1723
spec 10751 17 10752
refl 814
law 10754
subst 10750 732 10351 10753 10755
subst 10749 10421 10414 10430 10756
refl 817
law 10758
subst 10748 814 10414 10757 10759
subst 10741 10742 10732 10747 10760
refl 818
law 10762
subst 10740 817 10732 10761 10763
subst 10731 10733 10508 10739 10764
refl 819
law 10766
subst 10730 818 10508 10765 10767
subst 10506 10707 10509 10728 10768
subst 10506 10509 10371 10706 10769
refl 820
law 10771
subst 10505 819 10371 10770 10772
subst 10367 10372 10361 10504 10773
subst 10366 820 10361 10774 10772
+ 10355 10414
+ 10352 10776
+ 10350 10777
+ 64 10778
+ 17 10779
+ 17 1425
+ 10378 10781
+ 10375 10782
+ 10374 10783
+ 2140 10784
+ 117 10785
= 10786 1
+ 17 10778
+ 64 10788
+ 117 10784
+ 2140 10790
= 10791 10390
= 10790 1
+ 17 10777
+ 10350 10794
+ 117 10783
+ 10374 10796
= 10797 10397
= 10796 1
+ 17 10776
+ 10352 10800
+ 117 10782
+ 10375 10802
= 10803 10404
= 10802 1
+ 10355 10415
+ 117 10781
+ 10378 10807
= 10808 10411
refl 10806
law 10810
subst 10809 10415 10357 10420 10811
+ 117 10411
+ 10378 118
= 10813 10814
spec 3123 10355 3124
spec 10815 10414 10816
subst 10805 10806 10358 10812 10817
refl 10801
law 10819
subst 10804 10800 10358 10818 10820
+ 117 10404
+ 10375 118
= 10822 10823
spec 3123 10352 3124
spec 10824 10776 10825
subst 10799 10801 10359 10821 10826
refl 10795
law 10828
subst 10798 10794 10359 10827 10829
+ 117 10397
+ 10374 118
= 10831 10832
spec 3123 10350 3124
spec 10833 10777 10834
subst 10793 10795 10360 10830 10835
refl 10789
law 10837
subst 10792 10788 10360 10836 10838
+ 117 10390
+ 2140 118
= 10840 10841
spec 3123 64 3124
spec 10842 10778 10843
subst 10787 10789 10361 10839 10844
= 10348 118
= 10347 1
+ 1 2067
+ 51 10848
* 10849 10414
* 5 132
+ 5 10851
+ 51 10852
* 10853 10781
= 10854 1
+ 10350 10533
+ 64 10856
+ 10414 10857
+ 10374 10535
+ 2140 10859
+ 10781 10860
= 10861 1
+ 10355 10351
+ 10352 10863
+ 10350 10864
+ 64 10865
+ 5 10866
+ 10378 1425
+ 10375 10868
+ 10374 10869
+ 2140 10870
+ 17 10871
= 10872 1
+ 5 10865
+ 64 10874
+ 17 10870
+ 2140 10876
= 10877 10390
= 10876 1
+ 5 10864
+ 10350 10880
+ 17 10869
+ 10374 10882
= 10883 10397
= 10882 1
+ 5 10863
+ 10352 10886
+ 17 10868
+ 10375 10888
= 10889 10404
+ 17 10411
+ 10378 25
= 10891 10892
spec 9989 10355 9990
spec 10893 10351 10894
refl 10887
law 10896
subst 10890 10886 10776 10895 10897
+ 17 10404
+ 10375 25
= 10899 10900
spec 9989 10352 9990
spec 10901 10863 10902
subst 10885 10887 10777 10898 10903
refl 10881
law 10905
subst 10884 10880 10777 10904 10906
+ 17 10397
+ 10374 25
= 10908 10909
spec 9989 10350 9990
spec 10910 10864 10911
subst 10879 10881 10778 10907 10912
refl 10875
law 10914
subst 10878 10874 10778 10913 10915
+ 17 10390
+ 2140 25
= 10917 10918
spec 9989 64 9990
spec 10919 10865 10920
subst 10873 10875 10779 10916 10921
+ 10351 10857
+ 5 10923
+ 1425 10860
+ 17 10925
= 10926 25
= 10925 1
+ 10351 10856
+ 64 10929
+ 1425 10859
+ 2140 10931
= 10932 10390
= 10931 1
+ 10351 10533
+ 10350 10935
+ 1425 10535
+ 10374 10937
= 10938 10397
= 10937 1
+ 10351 10355
+ 10352 10941
+ 1425 10378
+ 10375 10943
= 10944 10404
spec 10428 10355 10429
refl 10942
law 10947
subst 10945 10941 10863 10946 10948
+ 1425 10404
+ 10375 10426
= 10950 10951
+ 9575 8
+ 9575 1
+ 5 10954
= 10953 10955
all 10956
spec 34 10351 1723
spec 10957 10352 10958
spec 10952 10355 10959
subst 10940 10942 10864 10949 10960
refl 10936
law 10962
subst 10939 10935 10864 10961 10963
+ 1425 10397
+ 10374 10426
= 10965 10966
spec 10957 10350 10958
spec 10967 10533 10968
subst 10934 10936 10865 10964 10969
refl 10930
law 10971
subst 10933 10929 10865 10970 10972
+ 1425 10390
+ 2140 10426
= 10974 10975
spec 10957 64 10958
spec 10976 10856 10977
subst 10928 10930 10866 10973 10978
refl 10924
law 10980
subst 10927 10923 10866 10979 10981
+ 10781 1
+ 17 10426
= 10983 10984
spec 9652 10351 9653
spec 10985 10857 10986
subst 10862 10924 10867 10982 10987
subst 10862 10867 10779 10922 10988
* 51 10414
* 10848 10414
+ 10990 10991
* 51 10781
* 10852 10781
+ 10993 10994
= 10995 1
+ 10414 10991
+ 10781 10994
= 10998 10983
= 10994 1
+ 10350 10355
+ 10732 11001
+ 10374 10378
+ 10734 11003
= 11004 1
+ 10352 11001
+ 64 11006
+ 10375 11003
+ 2140 11008
= 11009 10390
+ 10375 10397
+ 10374 10404
= 11011 11012
+ 10465 1
+ 5 11014
= 10468 11015
all 11016
spec 34 10352 1723
spec 11017 10350 11018
spec 11013 10355 11019
refl 11007
law 11021
subst 11010 11006 10856 11020 11022
spec 10737 11001 10738
subst 11005 11007 10857 11023 11024
* 2067 10414
+ 10742 11026
* 5 10781
* 10851 10781
+ 11028 11029
= 11030 1
+ 10732 11026
+ 10734 11029
= 11033 10735
= 11029 1
* 2067 5
* 2067 10351
+ 11036 11037
* 10851 17
* 10851 1425
+ 11039 11040
= 11041 1
+ 10350 11037
+ 10374 11040
= 11044 10397
= 11040 1
* 117 10351
* 1 11047
* 132 1425
* 5 11049
= 11050 59
= 11049 1
* 732 117
* 4489 132
= 11054 10221
refl 11053
law 11056
subst 11055 732 10351 10753 11057
= 1 11054
* 4489 1
* 132 676
= 11060 11061
all 10241
spec 86 117 1723
spec 11063 17 11064
spec 11062 117 11065
subst 11059 11053 11047 11066 11057
subst 11052 11053 10586 11058 11067
subst 11052 10586 10354 10598 11068
refl 11048
law 11070
subst 11051 11047 10354 11069 11071
* 10851 1
* 5 3622
= 11073 11074
spec 85 117 10226
spec 11075 10351 11076
subst 11046 11048 10355 11072 11077
refl 11043
law 11079
subst 11045 11037 10355 11078 11080
+ 1 11040
= 11041 11082
= 11039 1
* 1 153
* 5 151
= 11086 59
spec 10751 5 10752
refl 11085
law 11089
subst 11087 153 2033 11088 11090
spec 11075 5 11076
subst 11084 11085 10350 11091 11092
refl 11038
law 11094
subst 11083 11036 10350 11093 11095
subst 11042 11043 11001 11081 11096
* 10851 25
+ 11039 11073
= 11098 11099
* 17 230
* 11101 8
* 11101 5
* 11101 1
+ 11103 11104
= 11102 11105
all 11106
spec 74 2067 1723
spec 11107 5 11108
spec 11100 10351 11109
subst 11035 11038 11001 11097 11110
refl 11032
law 11112
subst 11034 11026 11001 11111 11113
+ 1 11029
= 11030 11115
refl 11027
law 11117
subst 11116 10742 10732 10747 11118
subst 11031 11032 11002 11114 11119
* 10852 1
+ 59 11073
= 11121 11122
spec 79 2067 9825
spec 11123 10414 11124
subst 11000 11027 11002 11120 11125
subst 11000 11002 10857 11025 11126
refl 10997
law 11128
subst 10999 10991 10857 11127 11129
+ 1 10994
= 10995 11131
= 10993 1
* 51 10351
+ 347 11134
* 51 1425
+ 2048 11136
= 11137 1
+ 5 11134
+ 17 11136
= 11140 25
spec 56 10351 1723
refl 11139
law 11143
subst 11141 11134 10351 11142 11144
+ 1 11136
= 11137 11146
refl 11135
law 11148
subst 11147 347 5 2157 11149
subst 11138 11139 10414 11145 11150
* 51 25
+ 2048 55
= 11152 11153
* 51 8
+ 347 55
= 11155 11156
all 11157
spec 74 51 1723
spec 11158 5 11159
spec 11154 10351 11160
subst 11133 11135 10414 11151 11161
refl 10992
law 11163
subst 11132 10990 10414 11162 11164
subst 10996 10997 10858 11130 11165
* 10853 1
+ 55 11121
= 11167 11168
spec 2061 10848 2062
spec 11169 10414 11170
subst 10855 10992 10858 11166 11171
subst 10855 10858 10779 10989 11172
* 10849 814
* 10853 10346
= 11175 11167
refl 11174
law 11177
subst 11176 814 10414 10757 11178
* 1 10346
= 10347 11180
= 941 1
+ 10848 51
+ 10852 51
= 11184 1
+ 51 2067
+ 1 11186
spec 3414 2067 3416
+ 2067 51
+ 1 11189
+ 10851 51
+ 5 11191
= 11192 8
+ 10851 1
+ 1 10851
= 11194 11195
spec 15 2067 1723
spec 11196 51 11197
refl 11190
law 11199
subst 11193 11189 11186 11198 11200
+ 10852 1
+ 5 11194
= 11202 11203
spec 22 2067 3427
spec 11204 51 11205
subst 11185 11190 11187 11201 11206
subst 11185 11187 10849 11188 11207
s 10848
= 1 11184
+ 10848 0
s 11211
+ 10852 0
s 11213
= 11214 198
add0 10848
law 11216
refl 11212
law 11218
subst 11215 11211 10848 11217 11219
addS 10848 0
law 11221
subst 11185 11212 11209 11220 11222
refl 11183
law 11224
subst 11210 11183 11209 11223 11225
= 941 198
= 236 1
* 3060 1
* 3115 5
= 11230 1
+ 55 676
+ 347 3863
= 11233 1
+ 1 676
+ 5 3863
= 11236 8
spec 10751 1 10752
refl 11235
law 11239
subst 11237 676 2067 11238 11240
+ 1 3863
= 11233 11242
refl 11232
law 11244
subst 11243 55 1 10281 11245
subst 11234 11235 10848 11241 11246
* 3115 1
+ 55 3622
= 11248 11249
spec 2061 117 2062
spec 11250 1 11251
subst 11231 11232 10848 11247 11252
= 236 64
refl 256
law 11255
subst 11254 251 3060 10725 11256
subst 11228 11229 10848 11253 11257
refl 813
law 11259
subst 11227 256 10848 11258 11260
subst 11182 11209 11183 11226 11261
subst 11182 11183 10849 11208 11262
refl 815
law 11264
subst 11181 813 10849 11263 11265
subst 10847 11174 10850 11179 11266
subst 10847 10850 10779 11173 11267
refl 816
law 11269
subst 10846 815 10779 11268 11270
subst 10349 10780 10361 10845 11271
subst 10349 10361 820 10775 11272
gen 11273
gen 11274
gen 11275
gen 11276
mp 825 10345 11277
intro 11278
imp 794 9110
all 11280
imp 11281 89
all 11282
imp 11283 89
imp 209 11284
all 11285
spec 11285 1 1723
spec 97 1 1723
mp 97 11287 11288
intro 11289
imp 268 9110
all 11291
imp 11292 89
all 11293
imp 11294 89
imp 224 11295
imp 11285 11296
all 11297
= 7 0
imp 11299 89
all 11300
imp 11301 89
imp 11302 803
all 11303
imp 11304 89
all 11305
imp 11306 89
imp 102 11307
ind 11285
s 2037
* 11310 1
* 284 0
s 11312
= 11311 11313
imp 11314 89
all 11315
imp 11316 89
imp 11302 11317
all 11318
spec 11305 0 1723
spec 186 1 1723
imp 102 191
imp 365 11322
spec 6020 0 6021
spec 11323 1 11324
mp 11302 11325 1723
mp 102 11326 4026
mp 185 11321 11327
intro 11328
dne 11329
intro 11330
gen 11331
mp 11319 11320 11332
intro 11333
intro 11334
mp 11308 11309 11335
spec 9045 5 9046
mp 107 11337 6001
mp 224 11338 1723
mp 209 1723 11339
= 7 228
imp 11341 89
all 11342
imp 11343 89
* 8527 17
s 11345
= 9120 11346
imp 11347 89
all 11348
imp 11349 89
imp 11344 11350
all 11351
imp 11352 89
all 11353
imp 11354 89
= 1869 9317
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
= 118 117
imp 11362 89
all 11363
imp 11364 89
* 865 5
= 11366 9329
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
all 11371
imp 11372 89
imp 9101 11373
imp 5926 11374
imp 8525 11375
imp 8522 11376
imp 8075 370
imp 667 11378
all 11379
* 960 5
s 9355
= 11381 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 224 11389
imp 8652 11390
imp 11380 11391
imp 8571 11392
all 11393
= 346 366
imp 11395 89
all 11396
imp 11397 89
imp 747 485
imp 667 11399
all 11400
* 992 5
* 7786 1
s 11403
= 11402 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
all 11409
imp 11410 89
imp 224 11411
imp 754 11412
imp 11401 11413
imp 11398 11414
all 11415
all 11416
spec 775 117 1723
spec 11417 17 11418
spec 11394 17 11419
spec 11377 5 11420
mp 743 11421 1723
mp 750 11422 1723
spec 97 17 1723
mp 11365 11423 11424
mp 1013 11425 1723
= 7 231
imp 11427 89
all 11428
imp 11429 89
* 9460 17
s 11431
= 9492 11432
imp 11433 89
all 11434
imp 11435 89
imp 11430 11436
all 11437
imp 11438 89
all 11439
imp 11440 89
= 7 476
imp 11442 89
all 11443
imp 11444 89
* 8795 1
* 8826 17
s 11447
= 11446 11448
imp 11449 89
all 11450
imp 11451 89
imp 11445 11452
all 11453
imp 11454 89
all 11455
imp 11456 89
* 132 11432
+ 11458 17
* 9460 11459
s 11460
= 9492 11461
imp 11462 89
all 11463
imp 11464 89
imp 11430 11465
all 11466
* 17 9317
+ 11468 1
spec 11455 11469 1723
* 992 1
= 11471 5
imp 11472 89
all 11473
imp 11474 89
s 9567
* 9174 11476
* 117 11476
+ 11478 5
* 8527 11479
s 11480
= 1 11461
* 9460 1
s 11483
* 132 11484
+ 11485 1
* 9460 11486
s 11487
* 9462 11484
= 11488 11489
* 8826 1
s 11491
* 5 11492
+ 11493 1
* 8826 11494
s 11495
* 8826 5
s 11497
* 11498 11492
= 11496 11499
all 11500
spec 786 8527 1723
spec 11501 117 11502
spec 11490 5 11503
refl 11481
law 11505
subst 11482 11481 11477 11504 11506
= 1 132
imp 11508 89
* 9462 11432
= 9492 11510
imp 11511 89
all 11512
imp 11513 89
* 8826 230
s 11515
= 11471 11516
imp 11517 89
all 11518
imp 11519 89
* 11516 5
= 11471 11521
imp 11522 89
all 11523
imp 11524 89
imp 11520 11525
= 9412 17
imp 11527 89
all 11528
imp 11529 89
= 9412 69
imp 11531 89
all 11532
imp 11533 89
imp 11530 11534
all 11535
* 198 475
s 11537
spec 687 11538 1723
spec 11536 9174 11539
spec 11526 11476 11540
= 7 230
imp 11542 89
all 11543
imp 11544 89
= 11446 11516
imp 11546 89
all 11547
imp 11548 89
imp 9489 11549
spec 11550 1 1723
spec 215 1 1723
spec 214 132 11552
spec 690 1 1723
spec 689 132 11554
mp 11430 11555 1723
mp 7931 11553 11556
mp 11509 11557 1723
mp 11545 11551 11558
mp 9496 11541 11559
mp 11514 1723 11560
intro 11561
* 8826 117
s 11563
* 11516 11564
= 11446 11565
imp 11566 89
all 11567
imp 11568 89
refl 1
law 11570
subst 1128 1 132 1723 11571
* 476 481
s 11573
* 11574 1
= 11575 5
imp 11576 89
all 11577
imp 11578 89
* 11476 9174
= 1 11510
* 9462 1
* 1 9462
= 11582 11583
spec 66 9174 1723
spec 11584 11476 11585
refl 11477
law 11587
subst 11581 11477 11580 11586 11588
* 7756 1
= 11590 11432
imp 11591 89
all 11592
imp 11593 89
= 11575 11564
imp 11595 89
all 11596
imp 11597 89
* 11564 5
= 11575 11599
imp 11600 89
all 11601
imp 11602 89
imp 11598 11603
* 1090 530
s 11605
* 11606 1
= 11607 17
imp 11608 89
all 11609
imp 11610 89
= 11607 69
imp 11612 89
all 11613
imp 11614 89
imp 11611 11615
all 11616
spec 687 7728 1723
spec 11617 11476 11618
spec 11604 9174 11619
* 7728 17
= 11621 11476
spec 11592 17 1723
mp 11622 11623 1723
intro 11624
mp 11594 11620 11625
subst 11579 11580 11477 11589 11626
subst 11569 132 1 11572 11627
mp 11514 1723 11628
intro 11629
mp 11509 11562 11630
intro 11631
dne 11632
subst 11475 11477 11481 11507 11633
intro 11634
gen 11635
mp 11467 11470 11636
intro 11637
mp 11457 1723 11638
intro 11639
gen 11640
mp 11358 1723 11641
intro 11642
dne 11643
mp 11441 1723 11644
intro 11645
gen 11646
mp 11361 11426 11647
intro 11648
dne 11649
mp 11355 1723 11650
intro 11651
gen 11652
mp 11283 11340 11653
intro 11654
dne 11655
intro 11656
intro 11657
gen 11658
mp 11298 11336 11659
mp 11286 11290 11660
intro 11661
intro 11662
gen 11663
gen 11664
mp 812 11279 11665
intro 11666
s 153
* 17 11668
+ 11669 5
* 117 11670
s 11671
= 11672 1
* 17 17
* 5 11674
* 1 11675
+ 2030 2140
+ 11676 11677
+ 51 11678
s 732
* 11680 11668
= 1 11681
= 11681 1
+ 51 2140
+ 51 2030
* 11684 11685
+ 51 10351
+ 51 2033
* 11687 11688
= 11689 1
+ 11676 2140
+ 11685 11691
* 5 10354
+ 11693 10351
+ 11688 11694
= 11695 1
+ 2030 11691
+ 51 11697
+ 2033 11694
+ 51 11699
= 11700 346
+ 11693 1
+ 2033 11702
+ 2033 1
+ 11693 11704
= 11703 11705
+ 10373 8
+ 10373 1
+ 5 11708
= 11707 11709
all 11710
spec 34 2030 1723
spec 11711 11676 11712
spec 11706 2140 11713
refl 11698
law 11715
subst 11701 11697 11678 11714 11716
+ 11688 1
+ 51 11704
= 11718 11719
+ 2041 1
= 11721 3413
all 11722
spec 23 51 1723
spec 11723 2030 11724
spec 11720 11691 11725
subst 11696 11698 11679 11717 11726
* 51 11685
* 2140 11685
+ 11728 11729
* 51 11688
* 10351 11688
+ 11731 11732
= 11733 1
+ 11685 11729
+ 11688 11732
= 11736 11718
= 11732 1
+ 2140 11676
+ 10351 1
+ 1 10351
= 11740 11741
spec 15 2140 1723
spec 11742 11676 11743
* 2140 2030
+ 10656 11745
* 10351 51
* 10351 2033
+ 11747 11748
= 11749 1
+ 2140 11745
+ 10351 11748
= 11752 11740
= 11748 1
* 1 11674
* 5 11755
* 5 10353
* 17 11757
= 11758 1
* 64 11674
spec 10665 11674 10666
* 59 11674
* 69 10353
* 1 10353
= 11763 11764
= 70 2030
spec 66 5 1723
spec 11766 1 11767
refl 11762
law 11769
subst 11765 59 64 11768 11770
= 1 11763
* 153 1
* 117 59
= 11773 11774
all 11775
spec 86 5 1723
spec 11776 1 11777
spec 84 11674 11778
subst 11772 11762 11756 11779 11770
subst 11759 11762 11760 11771 11780
subst 11759 11760 11676 11761 11781
* 17 2030
* 5 11783
* 117 2033
* 17 11785
= 11786 70
= 11785 1
* 2030 17
* 2033 1
* 5 676
= 11790 11791
spec 85 17 10226
spec 11792 17 11793
* 70 17
* 153 117
= 11796 2067
= 676 2067
spec 66 17 1723
spec 11798 1 11799
refl 11795
law 11801
subst 11797 70 2030 11800 11802
= 1 11796
spec 10595 1 10596
spec 11775 17 11805
subst 11804 11795 11783 11806 11802
subst 11788 11795 11789 11803 11807
subst 11788 11789 11755 11794 11808
refl 11784
law 11810
subst 11787 11783 11755 11809 11811
* 17 676
= 10683 11813
spec 11776 17 11777
spec 11814 2030 11815
subst 11754 11784 11756 11812 11816
subst 11754 11756 11676 11782 11817
refl 11751
law 11819
subst 11753 11745 11676 11818 11820
+ 1 11748
= 11749 11822
spec 53 2140 1723
refl 11746
law 11825
subst 11823 10656 2140 11824 11826
subst 11750 11751 11739 11821 11827
* 10351 346
+ 11747 10683
= 11829 11830
* 1425 8
* 1425 5
+ 11833 10591
= 11832 11834
all 11835
spec 74 2140 1723
spec 11836 51 11837
spec 11831 2030 11838
subst 11738 11746 11739 11828 11839
subst 11738 11739 11691 11744 11840
refl 11735
law 11842
subst 11737 11729 11691 11841 11843
+ 1 11732
= 11733 11845
= 11731 1
* 51 51
* 51 2030
+ 11848 11849
* 51 2033
+ 11848 11851
= 11852 1
+ 51 11849
+ 51 11851
= 11855 346
spec 56 2030 1723
refl 11854
law 11858
subst 11856 11849 2030 11857 11859
+ 1 11851
= 11852 11861
spec 56 51 1723
refl 11850
law 11864
subst 11862 11848 51 11863 11865
subst 11853 11854 11685 11860 11866
* 51 346
+ 11848 55
= 11868 11869
spec 11158 51 11159
spec 11870 2030 11871
subst 11847 11850 11685 11867 11872
refl 11730
law 11874
subst 11846 11728 11685 11873 11875
subst 11734 11735 11692 11844 11876
* 11687 1
+ 55 10683
= 11878 11879
spec 2061 2140 2062
spec 11880 11685 11881
subst 11690 11730 11692 11877 11882
subst 11690 11692 11679 11727 11883
* 11684 777
* 11687 11668
= 11886 11878
= 11668 1
+ 2030 51
= 11704 2052
spec 15 2030 1723
spec 11890 51 11891
s 2030
+ 2033 51
= 1 11894
= 11894 1
+ 2030 0
s 11897
+ 2033 0
s 11899
= 11900 198
add0 2030
law 11902
refl 11898
law 11904
subst 11901 11897 2030 11903 11905
addS 2030 0
law 11907
subst 11896 11898 11893 11906 11908
refl 11889
law 11910
subst 11895 11889 11893 11909 11911
= 11668 198
refl 777
law 11914
subst 11913 70 2030 11800 11915
subst 11888 11893 11889 11912 11916
subst 11888 11889 11685 11892 11917
refl 11885
law 11919
subst 11887 777 11685 11918 11920
* 1 11668
= 11681 11922
= 11680 1
+ 2140 51
spec 11742 51 11743
s 2140
+ 10351 51
= 1 11928
= 11928 1
+ 2140 0
s 11931
+ 10351 0
s 11933
= 11934 198
add0 2140
law 11936
refl 11932
law 11938
subst 11935 11931 2140 11937 11939
addS 2140 0
law 11941
subst 11930 11932 11927 11940 11942
refl 11925
law 11944
subst 11929 11925 11927 11943 11945
= 11680 198
spec 11798 5 11799
refl 782
law 11949
subst 11947 69 2140 11948 11950
subst 11924 11927 11925 11946 11951
subst 11924 11925 11684 11926 11952
refl 783
law 11954
subst 11923 782 11684 11953 11955
subst 11683 11885 11686 11921 11956
subst 11683 11686 11679 11884 11957
subst 11682 783 11679 11958 11955
+ 11678 51
+ 2033 10351
+ 11693 11961
+ 11962 51
= 11963 1
+ 51 11677
+ 11676 11965
+ 11693 346
+ 51 11702
= 11967 11968
* 17 10377
+ 11970 8
+ 11970 1
+ 5 11972
= 11971 11973
all 11974
spec 34 11676 1723
spec 11975 51 11976
spec 11969 11677 11977
+ 11677 51
+ 11676 11979
+ 11961 51
+ 11693 11981
= 11982 11702
= 11981 1
+ 2030 11684
+ 2033 346
= 11986 11719
spec 11711 51 11712
spec 11987 2140 11988
+ 2030 11925
+ 2033 11928
= 11991 11704
refl 11990
law 11993
subst 11992 11925 11684 11926 11994
+ 11961 1
+ 2033 11740
= 11996 11997
+ 10373 5
+ 11999 1
= 12000 11707
all 12001
spec 23 2030 1723
spec 12002 2140 12003
spec 11998 51 12004
subst 11984 11990 11985 11995 12005
subst 11984 11985 11965 11989 12006
refl 11980
law 12008
subst 11983 11979 11965 12007 12009
+ 11962 1
+ 11693 11996
= 12011 12012
+ 11970 5
+ 12014 1
= 12015 11971
all 12016
spec 23 11676 1723
spec 12017 11677 12018
spec 12013 51 12019
subst 11964 11980 11966 12010 12020
subst 11964 11966 11679 11978 12021
s 11678
= 1 11963
+ 11678 0
s 12025
+ 11962 0
s 12027
= 12028 198
add0 11678
law 12030
refl 12026
law 12032
subst 12029 12025 11678 12031 12033
addS 11678 0
law 12035
subst 11964 12026 12023 12034 12036
refl 11960
law 12038
subst 12024 11960 12023 12037 12039
= 11672 198
= 11671 1
* 1 2140
+ 12043 5
+ 1 12044
* 17 12045
* 5 10351
+ 12047 17
+ 5 12048
* 117 12049
= 12050 1
* 17 12044
+ 70 12052
* 117 12048
+ 153 12054
= 12055 1
+ 2030 12052
+ 2033 12054
= 12058 11704
= 12054 1
* 17 12043
+ 12061 69
* 117 12047
+ 12063 732
= 12064 1
+ 11676 69
+ 11693 732
= 12067 11702
refl 12066
law 12069
subst 12068 69 2140 11948 12070
+ 1 732
= 12064 12072
= 12063 1
* 17 2140
* 1 12075
* 5 11047
= 12077 59
= 11047 1
* 2140 17
spec 11814 17 11815
* 69 17
= 11053 2067
refl 12082
law 12084
subst 12083 69 2140 11948 12085
= 1 11053
* 732 1
* 117 70
= 12088 12089
spec 10595 5 10596
spec 12090 17 12091
subst 12087 12082 12075 12092 12085
subst 12079 12082 12080 12086 12093
subst 12079 12080 11675 12081 12094
refl 12076
law 12096
subst 12078 12075 11675 12095 12097
* 2030 2140
spec 11792 2140 11793
* 70 2140
* 153 10351
= 12102 10352
refl 12101
law 12104
subst 12103 70 2030 11800 12105
= 1 12102
spec 11775 2140 11805
subst 12107 12101 12061 12108 12105
subst 12074 12101 12099 12106 12109
subst 12074 12099 12076 12100 12110
subst 12074 12076 11676 12098 12111
refl 12062
law 12113
subst 12073 12061 11676 12112 12114
subst 12065 12066 11691 12071 12115
+ 12047 1
* 117 12117
+ 12063 676
= 12118 12119
spec 10564 12043 10565
spec 12120 5 12121
subst 12060 12062 11691 12116 12122
refl 12057
law 12124
subst 12059 12052 11691 12123 12125
+ 1 12054
= 12055 12127
refl 12053
law 12129
subst 12128 70 2030 11800 12130
subst 12056 12057 11697 12126 12131
spec 10564 1 10565
spec 9761 12044 12133
subst 12051 12053 11697 12132 12134
subst 12051 11697 11678 11714 12135
= 11671 676
= 11670 1
+ 12044 1
+ 12048 5
= 12140 1
+ 12043 13
+ 12047 8
+ 5 12117
= 12143 12144
* 17 1425
+ 12146 8
+ 12146 1
+ 5 12148
= 12147 12149
all 12150
spec 34 12043 1723
spec 12151 1 12152
spec 12145 5 12153
+ 12043 8
+ 12047 18
= 12156 12117
refl 12155
law 12158
subst 12157 8 13 9947 12159
+ 12048 1
+ 12047 25
= 12161 12162
+ 12146 5
+ 12164 1
= 12165 12147
all 12166
spec 23 12043 1723
spec 12167 5 12168
spec 12163 1 12169
subst 12141 12155 12142 12160 12170
subst 12141 12142 12045 12154 12171
= 11670 13
= 11669 1
* 5 11685
* 17 11688
= 12176 1
+ 5 12043
spec 2150 12043 2151
* 5 2030
+ 9745 12180
* 17 2033
+ 9748 12182
= 12183 1
+ 5 12180
+ 17 12182
= 12186 25
= 12182 1
* 64 17
spec 10665 17 10666
* 59 17
* 69 117
= 12192 2067
refl 12191
law 12194
subst 12193 59 64 11768 12195
= 1 12192
spec 84 17 11778
subst 12197 12191 12180 12198 12195
subst 12188 12191 12189 12196 12199
subst 12188 12189 12043 12190 12200
refl 12185
law 12202
subst 12187 12180 12043 12201 12203
+ 1 12182
= 12183 12205
refl 12181
law 12207
subst 12206 9745 5 9771 12208
subst 12184 12185 12178 12204 12209
spec 9778 2030 9779
subst 12177 12181 12178 12210 12211
subst 12177 12178 12044 12179 12212
= 11669 70
refl 778
law 12215
subst 12214 777 11685 11918 12216
subst 12174 12175 12044 12213 12217
refl 779
law 12219
subst 12173 778 12044 12218 12220
subst 12138 12139 12045 12172 12221
refl 780
law 12223
subst 12137 779 12045 12222 12224
subst 12042 12046 11678 12136 12225
refl 781
law 12227
subst 12041 780 11678 12226 12228
subst 11673 12023 11960 12040 12229
subst 11673 11960 11679 12022 12230
subst 11673 11679 783 11959 12231
gen 12232
gen 12233
gen 12234
mp 787 11667 12235
intro 12236
* 6824 5
* 7728 1
s 12239
= 12238 12240
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
all 12245
imp 12246 89
= 58 230
imp 12248 89
all 12249
spec 8524 198 1723
spec 450 1 1723
mp 450 12251 12252
= 118 132
imp 12254 89
all 12255
imp 12256 89
imp 911 191
imp 8369 12258
spec 6020 17 6021
spec 12259 117 12260
+ 198 5
= 12262 17
spec 792 5 1723
+ 6 17
= 12265 1
+ 51 13
+ 173 5
= 1 12268
= 12268 1
+ 3058 5
= 12271 1
+ 51 18
= 12273 346
refl 3413
law 12275
subst 12274 8 13 9947 12276
+ 3058 1
+ 51 25
= 12278 12279
spec 11723 5 11724
spec 12280 1 12281
subst 12272 3413 12267 12277 12282
= 12268 13
= 173 1
spec 2150 51 2151
= 1 3088
= 3088 1
= 3093 198
refl 2079
law 12290
subst 12289 2078 5 2630 12291
addS 5 0
law 12293
subst 12288 2079 6 12292 12294
refl 2073
law 12296
subst 12287 2073 6 12295 12297
subst 12285 2073 2041 12286 12298
refl 7
law 12300
subst 12284 6 2041 12299 12301
subst 12270 11721 12267 12283 12302
subst 12269 7 12267 12303 12301
+ 346 5
spec 11723 1 11724
spec 11722 5 12306
= 12265 42
refl 12262
law 12309
subst 12308 198 346 2092 12310
subst 12266 12305 12267 12307 12311
subst 12266 12267 7 12304 12312
subst 12266 7 17 1723 12313
mp 12263 12264 12314
intro 12315
mp 794 12261 12316
mp 12257 12317 1723
mp 9101 12253 12318
* 8673 5
s 11590
= 12320 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
* 6824 1
* 6823 6823
* 6823 12330
s 12331
= 12329 12332
imp 12333 89
all 12334
= 346 6823
imp 12336 89
all 12337
imp 12338 89
spec 730 755 1723
= 346 236
imp 12341 89
all 12342
imp 12343 89
imp 667 12344
imp 9264 12345
spec 674 173 1723
spec 12346 230 12347
mp 9260 12348 9295
mp 8571 12349 1723
mp 12339 12340 12350
* 231 481
s 12352
* 12353 5
s 11575
= 12354 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
* 228 17
* 228 8672
* 12363 12364
+ 12365 5
* 8673 12366
= 12367 12321
imp 12368 89
all 12369
imp 12370 89
* 251 6823
* 1943 12372
+ 12373 1
spec 12360 12374 1723
* 6824 12374
* 7728 12373
s 12377
= 12376 12378
spec 12369 12373 1723
= 12367 1
* 6824 12373
+ 12382 12329
* 8673 12365
+ 12384 12320
= 12385 1
+ 12382 12332
* 8672 8672
* 8672 12388
s 12389
+ 12384 12390
= 12391 1
* 864 12373
s 12393
+ 12382 12394
* 7641 12365
s 12396
+ 12384 12397
= 12398 1
+ 6824 864
* 12400 12373
s 12401
+ 8673 7641
* 12403 12365
s 12404
* 1 12365
s 12406
= 12405 12407
= 1 7756
= 7756 1
+ 251 173
* 12411 475
s 12412
+ 228 251
* 12414 366
s 12415
= 12416 1
+ 6823 864
s 12418
= 1 12403
+ 8673 1
+ 8672 1
s 12422
= 12421 12423
spec 11 6823 1723
spec 12424 864 12425
refl 12400
law 12427
subst 12420 12400 12419 12426 12428
= 12416 198
* 12414 1
+ 239 256
= 12431 12432
+ 231 5
* 12434 1
* 231 1
+ 12436 59
= 12435 12437
all 12438
spec 80 251 1723
spec 12439 173 12440
spec 12433 475 12441
refl 12413
law 12443
subst 12430 12412 12418 12442 12444
subst 12417 12419 12400 12429 12445
s 5023
= 7756 12447
+ 251 17
s 12449
= 1 12414
addS 251 17
law 12452
refl 12411
law 12454
subst 12451 12411 12450 12453 12455
= 231 198
+ 228 117
= 1 12458
refl 12449
law 12460
subst 12459 12449 132 1723 12461
refl 228
law 12463
subst 12457 132 12449 12462 12464
subst 9916 12450 12411 12456 12465
refl 7728
law 12467
subst 12448 228 12411 12466 12468
subst 12410 12413 12400 12446 12469
subst 12409 7728 12400 12470 12468
refl 12402
law 12472
subst 12408 12400 7728 12471 12473
+ 12382 12393
s 12475
+ 12384 12396
s 12477
= 12478 198
= 1 12404
* 12403 1
* 8673 1
* 7641 1
+ 12482 12483
= 12481 12484
+ 12353 5
* 12486 1
* 12353 1
+ 12488 59
= 12487 12489
all 12490
spec 80 6824 1723
spec 12491 864 12492
spec 12485 12373 12493
refl 12401
law 12495
subst 12480 12401 12475 12494 12496
refl 12476
law 12498
subst 12479 12475 12401 12497 12499
addS 12382 12393
law 12501
subst 12399 12476 12402 12500 12502
subst 12399 12402 12378 12474 12503
+ 12384 198
= 12391 12505
= 1 12396
= 12396 1
* 173 1943
* 475 12372
* 12509 12510
* 366 12364
* 1 12512
= 12513 12389
* 251 12363
= 1 12515
= 12515 1
* 173 5
* 251 12518
* 251 17
* 228 12520
= 12521 239
refl 12519
law 12523
subst 12522 12518 475 1723 12524
+ 12047 2033
+ 2140 12526
+ 5 12527
= 1 12521
= 12521 1
+ 5 2140
* 3060 12531
* 3115 10356
= 12533 1
+ 12531 12526
+ 10356 1
+ 17 11740
= 12536 12537
spec 9652 2140 9653
spec 12538 12526 12539
* 51 12531
* 117 12531
+ 12541 12542
* 51 10356
* 132 10356
+ 12544 12545
= 12546 1
+ 12531 12542
+ 10356 12545
= 12549 12536
= 12545 1
+ 2033 12047
+ 1 10373
= 11708 12553
spec 15 2033 1723
spec 12554 12047 12555
* 117 2140
+ 153 12557
* 132 10351
+ 151 12559
= 12560 1
+ 2033 12557
+ 10373 12559
= 12563 11708
= 12559 1
* 5 732
* 17 4489
= 12567 70
refl 12566
law 12569
subst 12568 732 10351 10753 12570
* 2033 17
* 10373 1
* 17 3622
= 12573 12574
spec 11776 117 11777
spec 12575 17 12576
* 153 17
* 151 117
= 12579 2067
refl 12578
law 12581
subst 12580 153 2033 11088 12582
= 1 12579
* 151 1
* 132 70
= 12585 12586
spec 11063 5 11064
spec 12587 17 12588
subst 12584 12578 12557 12589 12582
subst 12565 12578 12572 12583 12590
subst 12565 12572 12566 12577 12591
subst 12565 12566 12047 12571 12592
refl 12562
law 12594
subst 12564 12557 12047 12593 12595
+ 1 12559
= 12560 12597
refl 12558
law 12599
subst 12598 153 2033 11088 12600
subst 12561 12562 12552 12596 12601
* 132 25
+ 151 3622
= 12603 12604
* 230 8
+ 3793 3630
= 12606 12607
all 12608
spec 74 117 1723
spec 12609 5 12610
spec 12605 2140 12611
subst 12551 12558 12552 12602 12612
subst 12551 12552 12526 12556 12613
refl 12548
law 12615
subst 12550 12542 12526 12614 12616
+ 1 12545
= 12546 12618
= 12544 1
* 51 2140
+ 347 12621
+ 2048 11134
= 12623 1
+ 5 12621
+ 17 11134
= 12626 25
spec 56 2140 1723
refl 12625
law 12629
subst 12627 12621 2140 12628 12630
+ 1 11134
= 12623 12632
refl 12622
law 12634
subst 12633 347 5 2157 12635
subst 12624 12625 12531 12631 12636
spec 11154 2140 11160
subst 12620 12622 12531 12637 12638
refl 12543
law 12640
subst 12619 12541 12531 12639 12641
subst 12547 12548 12535 12617 12642
spec 11250 12531 11251
subst 12534 12543 12535 12643 12644
subst 12534 12535 12528 12540 12645
* 3060 12518
* 3115 12520
= 12648 11248
= 12520 1
* 3058 5
* 3060 17
= 12652 1
+ 347 69
+ 2048 732
= 12655 1
+ 5 69
+ 17 732
= 12658 25
refl 12657
law 12660
subst 12659 69 2140 11948 12661
= 12655 12072
refl 12654
law 12664
subst 12663 347 5 2157 12665
subst 12656 12657 12531 12662 12666
= 11229 11232
spec 2061 17 2062
spec 12668 5 12669
subst 12653 12654 12531 12667 12670
= 12520 2030
refl 12518
law 12673
subst 12672 173 3058 3105 12674
subst 12650 12651 12531 12671 12675
refl 12647
law 12677
subst 12649 12518 12531 12676 12678
* 1 12520
= 12521 12680
subst 12681 251 3060 10725 12524
subst 12530 12647 12532 12679 12682
subst 12530 12532 12528 12646 12683
subst 12529 12519 12528 12684 12524
+ 5 2033
* 3058 12686
+ 17 10373
* 3060 12688
= 12689 1
+ 2140 12047
+ 12686 12691
+ 10351 12146
+ 12688 12693
= 12694 1
+ 2033 12691
+ 5 12696
+ 10373 12693
+ 17 12698
= 12699 25
= 12698 1
+ 2140 12552
+ 10373 12146
+ 10351 12703
= 12704 11740
refl 12702
law 12706
subst 12705 12552 12526 12556 12707
+ 10373 11740
+ 10351 11708
= 12709 12710
+ 1428 8
+ 1428 1
+ 5 12713
= 12712 12714
all 12715
spec 34 2033 1723
spec 12716 2140 12717
spec 12711 12047 12718
subst 12701 12702 12527 12708 12719
refl 12697
law 12721
subst 12700 12696 12527 12720 12722
+ 12688 1
+ 17 11708
= 12724 12725
spec 9652 2033 9653
spec 12726 12691 12727
subst 12695 12697 12528 12723 12728
* 51 12686
* 17 12686
+ 12730 12731
* 51 12688
* 117 12688
+ 12733 12734
= 12735 1
+ 12686 12731
+ 12688 12734
= 12738 12724
= 12734 1
+ 69 12182
* 117 10373
+ 732 12742
= 12743 1
+ 2140 12182
+ 10351 12742
= 12746 11740
= 12742 1
* 2140 117
spec 11814 117 11815
* 732 132
= 12751 10221
refl 12192
law 12753
subst 12752 69 2140 11948 12754
= 1 12751
spec 12090 117 12091
subst 12756 12192 12182 12757 12754
subst 12748 12192 12749 12755 12758
subst 12748 12749 12047 12750 12759
refl 12745
law 12761
subst 12747 12182 12047 12760 12762
+ 1 12742
= 12743 12764
refl 12741
law 12766
subst 12765 69 2140 11948 12767
subst 12744 12745 12691 12763 12768
* 117 25
+ 732 676
= 12770 12771
spec 10564 5 10565
spec 12772 2033 12773
subst 12740 12741 12691 12769 12774
refl 12737
law 12776
subst 12739 12731 12691 12775 12777
+ 1 12734
= 12735 12779
= 12733 1
+ 347 11851
* 51 10373
+ 2048 12783
= 12784 1
+ 5 11851
+ 17 12783
= 12787 25
spec 56 2033 1723
refl 12786
law 12790
subst 12788 11851 2033 12789 12791
+ 1 12783
= 12784 12793
refl 12782
law 12795
subst 12794 347 5 2157 12796
subst 12785 12786 12686 12792 12797
spec 11154 2033 11160
subst 12781 12782 12686 12798 12799
refl 12732
law 12801
subst 12780 12730 12686 12800 12802
subst 12736 12737 12692 12778 12803
spec 12668 12686 12669
subst 12690 12732 12692 12804 12805
subst 12690 12692 12528 12729 12806
* 3058 1943
* 3060 12363
= 12809 11229
= 12363 1
* 3060 5
* 3115 17
= 12813 1
+ 347 153
+ 2048 151
= 12816 1
+ 5 153
+ 17 151
= 12819 25
refl 12818
law 12821
subst 12820 153 2033 11088 12822
+ 1 151
= 12816 12824
refl 12815
law 12826
subst 12825 347 5 2157 12827
subst 12817 12818 12686 12823 12828
spec 11250 5 11251
subst 12814 12815 12686 12829 12830
= 12363 2030
refl 1943
law 12833
subst 12832 251 3060 10725 12834
subst 12811 12812 12686 12831 12835
refl 12808
law 12837
subst 12810 1943 12686 12836 12838
* 1 12363
= 12515 12840
refl 12509
law 12842
subst 12841 173 3058 3105 12843
subst 12517 12808 12687 12839 12844
subst 12517 12687 12528 12807 12845
subst 12517 12528 12519 12685 12846
subst 12517 12519 6823 12525 12847
subst 12516 12509 6823 12848 12843
* 8672 1
= 12850 12389
= 1 12512
= 12512 1
* 475 251
* 12854 6823
* 366 228
* 12856 8672
* 1 8672
= 12857 12858
spec 5024 251 5025
refl 12855
law 12861
subst 12859 12854 6823 12860 12862
= 1 12857
* 12856 1
* 366 239
= 12865 12866
* 481 5
* 12868 1
* 481 59
= 12869 12870
all 12871
spec 86 475 1723
spec 12872 251 12873
spec 12867 6823 12874
subst 12864 12855 12510 12875 12862
subst 12853 12855 12330 12863 12876
refl 12510
law 12878
subst 12852 12510 12330 12877 12879
refl 12331
law 12881
subst 12851 12330 12510 12880 12882
subst 12514 6823 12509 12849 12883
* 12363 1
* 7641 12885
* 12515 3972
= 12886 12887
* 7687 59
* 236 5006
= 12889 12890
all 12891
* 231 17
* 12893 59
* 547 70
= 12894 12895
all 12896
all 12897
spec 738 173 1723
spec 12898 475 12899
spec 12892 1943 12900
spec 12888 12372 12901
subst 12508 12511 12331 12884 12902
refl 12393
law 12904
subst 12507 12393 12331 12903 12905
refl 12387
law 12907
subst 12506 12331 12393 12906 12908
subst 12392 12395 12378 12504 12909
+ 12384 1
= 12385 12911
refl 12383
law 12913
subst 12912 12329 12332 1723 12914
subst 12386 12387 12378 12910 12915
+ 12365 1
* 8673 12917
+ 12384 12482
= 12918 12919
* 12353 8
+ 12354 12488
= 12921 12922
all 12923
spec 74 6824 1723
spec 12924 12373 12925
spec 12920 1 12926
subst 12381 12383 12378 12916 12927
mp 12379 12380 12928
intro 12929
mp 12371 12375 12930
intro 12931
mp 12362 1723 12932
intro 12933
gen 12934
mp 12335 12351 12935
intro 12936
dne 12937
mp 12328 1723 12938
intro 12939
gen 12940
mp 12250 12319 12941
intro 12942
dne 12943
mp 12247 1723 12944
intro 12945
gen 12946
mp 223 1723 12947
intro 12948
dne 12949
intro 12950
intro 12951
intro 12952
intro 12953
gen 12954
gen 12955
gen 12956
gen 12957
mp 776 12237 12958
intro 12959
* 4489 69
= 12961 1
* 117 83
* 117 69
* 132 12964
= 12965 1
* 117 10664
* 151 153
= 1 12968
spec 12587 70 12588
refl 734
law 12971
subst 12969 734 12967 12970 12972
= 12965 3622
= 12964 1
* 17 153
= 1 12976
= 12976 1
= 12976 70
refl 10664
law 12980
subst 12979 70 2030 11800 12981
subst 12978 12180 12043 12201 12982
subst 12977 10664 12043 12983 12981
* 17 64
= 12557 1
* 1 69
= 12566 59
refl 12987
law 12989
subst 12988 69 2140 11948 12990
* 2030 5
spec 11792 5 11793
* 70 5
= 12578 2030
refl 12994
law 12996
subst 12995 70 2030 11800 12997
= 1 12578
spec 11775 5 11805
subst 12999 12994 12985 13000 12997
subst 12986 12994 12992 12998 13001
subst 12986 12992 12987 12993 13002
subst 12986 12987 12043 12991 13003
= 12964 676
refl 83
law 13006
subst 13005 59 64 11768 13007
subst 12975 12985 12043 13004 13008
subst 12975 12043 10664 12984 13009
refl 12963
law 13011
subst 12974 83 10664 13010 13012
subst 12966 12967 734 12973 13013
spec 11062 59 11065
subst 12962 12963 734 13014 13015
gen 13016
gen 13017
gen 13018
gen 13019
mp 739 12960 13020
intro 13021
spec 721 1 1723
mp 667 13023 1723
* 173 1
* 17 11674
s 13026
= 13025 13027
imp 13028 89
all 13029
imp 13030 89
s 59
* 6 13032
= 13033 725
spec 13029 13032 1723
s 64
* 198 13036
* 1 1
* 1 13038
s 13039
= 13037 13040
subst 2765 5 198 1723 3020
* 6 5
s 13043
* 379 13044
= 13045 1
+ 13038 13039
+ 13038 13047
+ 13038 13048
+ 1 13049
+ 1 13050
+ 1 13051
+ 51 13052
+ 51 13053
* 198 198
* 198 13055
s 13056
* 6 6
* 6 13058
s 13059
= 1 13060
= 13060 1
+ 13053 51
+ 723 724
+ 723 13064
+ 723 13065
+ 5 13066
+ 5 13067
+ 5 13068
+ 51 13069
+ 13070 51
= 13071 1
+ 13052 51
+ 51 13073
+ 13069 51
+ 51 13075
= 13076 346
= 13075 1
+ 51 13051
+ 1 13079
spec 3414 13051 3416
+ 13051 51
+ 1 13082
+ 13068 51
+ 5 13084
= 13085 8
= 13084 1
+ 51 13050
+ 1 13088
spec 3414 13050 3416
+ 13050 51
+ 1 13091
+ 13067 51
+ 5 13093
= 13094 8
= 13093 1
+ 51 13049
+ 1 13097
spec 3414 13049 3416
+ 13049 51
+ 1 13100
+ 13066 51
+ 5 13102
= 13103 8
= 13102 1
+ 51 13048
+ 13038 13106
+ 723 346
+ 723 1
+ 51 13109
= 13108 13110
+ 11674 8
+ 11674 1
+ 5 13113
= 13112 13114
all 13115
spec 34 13038 1723
spec 13116 51 13117
spec 13111 13048 13118
+ 13048 51
+ 13038 13120
+ 13065 51
+ 723 13122
= 13123 13109
= 13122 1
+ 51 13047
+ 13038 13126
spec 13111 13047 13118
+ 13047 51
+ 13038 13129
+ 13064 51
+ 723 13131
= 13132 13109
= 13131 1
+ 51 13039
+ 13038 13135
spec 13111 13039 13118
+ 13039 51
+ 13038 13138
+ 724 51
+ 723 13140
= 13141 13109
+ 724 1
+ 1 724
= 13143 13144
spec 15 13039 1723
spec 13145 51 13146
refl 13139
law 13148
subst 13142 13138 13135 13147 13149
+ 13064 1
+ 723 13143
= 13151 13152
+ 11674 5
+ 13154 1
= 13155 13112
all 13156
spec 23 13038 1723
spec 13157 13039 13158
spec 13153 51 13159
subst 13134 13139 13136 13150 13160
subst 13134 13136 13126 13137 13161
refl 13130
law 13163
subst 13133 13129 13126 13162 13164
+ 13065 1
+ 723 13151
= 13166 13167
spec 13157 13047 13158
spec 13168 51 13169
subst 13125 13130 13127 13165 13170
subst 13125 13127 13106 13128 13171
refl 13121
law 13173
subst 13124 13120 13106 13172 13174
+ 13066 1
+ 723 13166
= 13176 13177
spec 13157 13048 13158
spec 13178 51 13179
subst 13105 13121 13107 13175 13180
subst 13105 13107 13097 13119 13181
refl 13101
law 13183
subst 13104 13100 13097 13182 13184
+ 13067 1
+ 5 13176
= 13186 13187
spec 22 13049 3427
spec 13188 51 13189
subst 13096 13101 13098 13185 13190
subst 13096 13098 13088 13099 13191
refl 13092
law 13193
subst 13095 13091 13088 13192 13194
+ 13068 1
+ 5 13186
= 13196 13197
spec 22 13050 3427
spec 13198 51 13199
subst 13087 13092 13089 13195 13200
subst 13087 13089 13079 13090 13201
refl 13083
law 13203
subst 13086 13082 13079 13202 13204
+ 13069 1
+ 5 13196
= 13206 13207
spec 22 13051 3427
spec 13208 51 13209
subst 13078 13083 13080 13205 13210
subst 13078 13080 13053 13081 13211
refl 13074
law 13213
subst 13077 13073 13053 13212 13214
+ 13070 1
+ 51 13206
= 13216 13217
spec 11723 13052 11724
spec 13218 51 13219
subst 13072 13074 13054 13215 13220
s 13053
= 1 13071
+ 13053 0
s 13224
+ 13070 0
s 13226
= 13227 198
add0 13053
law 13229
refl 13225
law 13231
subst 13228 13224 13053 13230 13232
addS 13053 0
law 13234
subst 13072 13225 13222 13233 13235
refl 13063
law 13237
subst 13223 13063 13222 13236 13238
= 13060 198
= 13059 1
+ 1 13038
+ 1 13242
+ 51 13243
* 346 13244
+ 5 723
+ 5 13246
+ 51 13247
* 2041 13248
= 13249 1
+ 1 13048
+ 13244 13251
+ 5 13065
+ 13248 13253
= 13254 1
+ 13243 13251
+ 51 13256
+ 13247 13253
+ 51 13258
= 13259 346
= 13258 1
+ 13242 13251
+ 1 13262
+ 13246 13253
+ 5 13264
= 13265 8
= 13264 1
+ 13038 13251
+ 1 13268
+ 723 13253
+ 5 13270
= 13271 8
+ 723 8
+ 5 13109
= 13273 13274
spec 13116 1 13117
spec 13275 13048 13276
refl 13269
law 13278
subst 13272 13268 13050 13277 13279
+ 13246 1
= 13281 13274
spec 22 13038 3427
spec 13282 13251 13283
subst 13267 13269 13051 13280 13284
refl 13263
law 13286
subst 13266 13262 13051 13285 13287
+ 13247 1
+ 5 13281
= 13289 13290
spec 22 13242 3427
spec 13291 13251 13292
subst 13261 13263 13052 13288 13293
refl 13257
law 13295
subst 13260 13256 13052 13294 13296
+ 13248 1
+ 51 13289
= 13298 13299
spec 11723 13243 11724
spec 13300 13251 13301
subst 13255 13257 13053 13297 13302
* 51 13244
* 1 13244
+ 13304 13305
* 51 13248
* 5 13248
+ 13307 13308
= 13309 1
+ 13244 13305
+ 13248 13308
= 13312 13298
= 13308 1
* 1 13243
+ 52 13315
* 5 13247
+ 9745 13317
= 13318 1
+ 1 13315
+ 5 13317
= 13321 8
= 13317 1
* 1 13242
+ 13038 13324
* 5 13246
+ 723 13326
= 13327 13109
* 5 8
+ 723 59
= 13329 13330
spec 73 1 9799
spec 13331 13038 13332
refl 13325
law 13334
subst 13328 13324 13047 13333 13335
spec 13331 13242 13332
subst 13323 13325 13048 13336 13337
refl 13320
law 13339
subst 13322 13315 13048 13338 13340
+ 1 13317
= 13318 13342
refl 13316
law 13344
subst 13343 52 1 9807 13345
subst 13319 13320 13251 13341 13346
spec 9814 13243 9815
subst 13314 13316 13251 13347 13348
refl 13311
law 13350
subst 13313 13305 13251 13349 13351
+ 1 13308
= 13309 13353
= 13307 1
* 51 13243
+ 11848 13356
* 51 13247
+ 11848 13358
= 13359 1
+ 51 13356
+ 51 13358
= 13362 346
= 13358 1
* 51 13242
+ 55 13365
* 51 13246
+ 347 13367
= 13368 1
+ 1 13365
+ 5 13367
= 13371 8
= 13367 1
* 51 13038
+ 55 13374
* 51 723
+ 347 13376
= 13377 1
+ 1 13374
+ 5 13376
= 13380 8
spec 56 13038 1723
refl 13379
law 13383
subst 13381 13374 13038 13382 13384
+ 1 13376
= 13377 13386
refl 13375
law 13388
subst 13387 55 1 10281 13389
subst 13378 13379 13242 13385 13390
spec 11158 1 11159
spec 11157 13038 13392
subst 13373 13375 13242 13391 13393
refl 13370
law 13395
subst 13372 13365 13242 13394 13396
+ 1 13367
= 13368 13398
refl 13366
law 13400
subst 13399 55 1 10281 13401
subst 13369 13370 13243 13397 13402
spec 11157 13242 13392
subst 13364 13366 13243 13403 13404
refl 13361
law 13406
subst 13363 13356 13243 13405 13407
+ 1 13358
= 13359 13409
refl 13357
law 13411
subst 13410 11848 51 11863 13412
subst 13360 13361 13244 13408 13413
spec 11870 13243 11871
subst 13355 13357 13244 13414 13415
refl 13306
law 13417
subst 13354 13304 13244 13416 13418
subst 13310 13311 13252 13352 13419
spec 2060 13244 2063
subst 13250 13306 13252 13420 13421
subst 13250 13252 13053 13303 13422
* 346 13055
* 2041 13058
= 13425 2058
= 13058 1
* 346 346
* 2041 2041
= 13429 1
+ 346 13242
spec 11722 13242 12306
* 1 346
+ 11868 13433
* 51 2041
* 5 2041
+ 13435 13436
= 13437 1
+ 346 13433
+ 2041 13436
= 13440 11721
= 13436 1
+ 52 13038
+ 9745 723
+ 1 723
= 13444 13445
refl 13443
law 13447
subst 13446 52 1 9807 13448
spec 9814 1 9815
subst 13442 13443 13242 13449 13450
refl 13439
law 13452
subst 13441 13433 13242 13451 13453
+ 1 13436
= 13437 13455
= 13435 1
+ 11848 347
= 13458 1
+ 51 55
+ 51 347
= 13461 346
refl 13460
law 13463
subst 13462 55 1 10281 13464
+ 1 347
= 13458 13466
refl 11869
law 13468
subst 13467 11848 51 11863 13469
subst 13459 13460 346 13465 13470
spec 11870 1 11871
subst 13457 11869 346 13471 13472
refl 13434
law 13474
subst 13456 11868 346 13473 13475
subst 13438 13439 13431 13454 13476
spec 2060 346 2063
subst 13430 13434 13431 13477 13478
subst 13430 13431 13244 13432 13479
* 346 198
* 2041 6
= 13482 2058
refl 13481
law 13484
subst 13483 198 346 2092 13485
* 1 6
= 13058 13487
refl 13055
law 13489
subst 13488 198 346 2092 13490
subst 13427 13481 13428 13486 13491
subst 13427 13428 13244 13480 13492
refl 13424
law 13494
subst 13426 13055 13244 13493 13495
* 1 13058
= 13059 13497
refl 13056
law 13499
subst 13498 198 346 2092 13500
subst 13241 13424 13245 13496 13501
subst 13241 13245 13053 13423 13502
refl 13057
law 13504
subst 13240 13056 13053 13503 13505
subst 13062 13222 13063 13239 13506
subst 13062 13063 13054 13221 13507
subst 13061 13057 13054 13508 13505
+ 51 346
+ 51 13242
* 13510 13511
+ 51 2041
+ 51 13246
* 13513 13514
= 13515 1
+ 1 13251
+ 51 13517
+ 13511 13518
+ 5 13253
+ 51 13520
+ 13514 13521
= 13522 1
+ 13242 13518
+ 51 13524
+ 13246 13521
+ 51 13526
= 13527 346
= 13526 1
+ 13038 13518
+ 1 13530
+ 723 13521
+ 5 13532
= 13533 8
= 13532 1
+ 13038 13517
+ 51 13536
+ 723 13520
+ 51 13538
= 13539 346
= 13538 1
spec 13275 13251 13276
subst 13541 13269 13051 13280 13542
refl 13537
law 13544
subst 13540 13536 13051 13543 13545
spec 13111 13517 13118
subst 13535 13537 13079 13546 13547
refl 13531
law 13549
subst 13534 13530 13079 13548 13550
spec 13282 13518 13283
subst 13529 13531 13080 13551 13552
subst 13529 13080 13053 13081 13553
refl 13525
law 13555
subst 13528 13524 13053 13554 13556
+ 13514 1
+ 51 13281
= 13558 13559
spec 11723 13242 11724
spec 13560 13518 13561
subst 13523 13525 13054 13557 13562
* 51 13511
* 346 13511
+ 13564 13565
* 51 13514
* 2041 13514
+ 13567 13568
= 13569 1
+ 13511 13565
+ 13514 13568
= 13572 13558
= 13568 1
+ 1 13047
+ 13511 13575
+ 5 13064
+ 13514 13577
= 13578 1
+ 13242 13575
+ 51 13580
+ 13246 13577
+ 51 13582
= 13583 346
= 13582 1
+ 13038 13575
+ 1 13586
+ 723 13577
+ 5 13588
= 13589 8
spec 13275 13047 13276
refl 13587
law 13592
subst 13590 13586 13251 13591 13593
spec 13282 13575 13283
subst 13585 13587 13517 13594 13595
refl 13581
law 13597
subst 13584 13580 13517 13596 13598
spec 13560 13575 13561
subst 13579 13581 13518 13599 13600
* 1 13511
+ 13564 13602
* 5 13514
+ 13567 13604
= 13605 1
+ 13511 13602
+ 13514 13604
= 13608 13558
= 13604 1
+ 52 13324
+ 9745 13326
= 13612 1
+ 1 13324
+ 5 13326
= 13615 8
refl 13614
law 13617
subst 13616 13324 13047 13333 13618
+ 1 13326
= 13612 13620
refl 13611
law 13622
subst 13621 52 1 9807 13623
subst 13613 13614 13575 13619 13624
spec 9814 13242 9815
subst 13610 13611 13575 13625 13626
refl 13607
law 13628
subst 13609 13602 13575 13627 13629
+ 1 13604
= 13605 13631
= 13567 1
+ 11848 13365
+ 11848 13367
= 13635 1
+ 51 13365
+ 51 13367
= 13638 346
refl 13637
law 13640
subst 13639 13365 13242 13394 13641
= 13635 13398
refl 13634
law 13644
subst 13643 11848 51 11863 13645
subst 13636 13637 13511 13642 13646
spec 11870 13242 11871
subst 13633 13634 13511 13647 13648
refl 13603
law 13650
subst 13632 13564 13511 13649 13651
subst 13606 13607 13576 13630 13652
spec 2060 13511 2063
subst 13574 13603 13576 13653 13654
subst 13574 13576 13518 13601 13655
refl 13571
law 13657
subst 13573 13565 13518 13656 13658
+ 1 13568
= 13569 13660
refl 13566
law 13662
subst 13661 13564 13511 13649 13663
subst 13570 13571 13519 13659 13664
* 13513 1
+ 55 2058
= 13666 13667
spec 2061 346 2062
spec 13668 13511 13669
subst 13516 13566 13519 13665 13670
subst 13516 13519 13054 13563 13671
* 198 1
s 13673
* 13510 13674
* 13513 13044
= 13676 13666
= 13044 1
+ 13242 51
+ 13246 51
= 13680 1
+ 51 13038
+ 1 13682
spec 3414 13038 3416
+ 13038 51
+ 1 13685
+ 723 51
+ 5 13687
= 13688 8
= 13109 13445
spec 15 13038 1723
spec 13690 51 13691
refl 13686
law 13693
subst 13689 13685 13682 13692 13694
spec 13282 51 13283
subst 13681 13686 13683 13695 13696
subst 13681 13683 13511 13684 13697
s 13242
= 1 13680
+ 13242 0
s 13701
+ 13246 0
s 13703
= 13704 198
add0 13242
law 13706
refl 13702
law 13708
subst 13705 13701 13242 13707 13709
addS 13242 0
law 13711
subst 13681 13702 13699 13710 13712
refl 13679
law 13714
subst 13700 13679 13699 13713 13715
= 13044 198
= 13043 1
* 346 1
* 2041 5
= 13720 1
+ 55 13038
+ 347 723
= 13723 13445
refl 13722
law 13725
subst 13724 55 1 10281 13726
spec 2060 1 2063
subst 13721 13722 13242 13727 13728
= 13043 64
refl 13673
law 13731
subst 13730 198 346 2092 13732
subst 13718 13719 13242 13729 13733
refl 13674
law 13735
subst 13717 13673 13242 13734 13736
subst 13678 13699 13679 13716 13737
subst 13678 13679 13511 13698 13738
refl 13675
law 13740
subst 13677 13674 13511 13739 13741
* 1 13044
= 13045 13743
s 198
= 379 1
+ 346 51
+ 2041 51
= 13748 1
+ 51 2070
+ 51 2073
= 13751 346
refl 13750
law 13753
subst 13752 2070 346 2072 13754
spec 11722 51 12306
subst 13749 13750 13510 13755 13756
s 346
= 1 13748
+ 346 0
s 13760
+ 2041 0
s 13762
= 13763 198
add0 346
law 13765
refl 13761
law 13767
subst 13764 13760 346 13766 13768
addS 346 0
law 13770
subst 13749 13761 13758 13769 13771
refl 13747
law 13773
subst 13759 13747 13758 13772 13774
= 379 198
refl 13745
law 13777
subst 13776 198 346 2092 13778
subst 13746 13758 13747 13775 13779
subst 13746 13747 13510 13757 13780
* 13745 13674
refl 13782
law 13783
subst 13744 13745 13510 13781 13784
subst 13046 13675 13512 13742 13785
subst 13046 13512 13054 13672 13786
subst 13046 13054 13057 13509 13787
subst 13041 198 5 13042 13788
mp 13034 13035 13789
intro 13790
mp 13031 1723 13791
intro 13792
gen 13793
mp 201 13024 13794
intro 13795
dne 13796
intro 13797
gen 13798
mp 731 13022 13799
intro 13800
spec 203 1 1723
imp 2529 89
imp 667 13803
spec 194 0 1723
spec 13804 1 13805
mp 667 13806 1723
subst 1128 1 0 1723 11571
mp 2529 13807 13808
intro 13809
mp 197 13802 13810
intro 13811
gen 13812
mp 722 13801 13813
intro 13814
= 8 251
imp 13816 89
all 13817
imp 13818 89
imp 13819 706
imp 667 13820
all 13821
imp 13822 710
imp 13823 89
imp 13824 89
imp 667 13825
imp 13826 89
imp 13827 89
all 13828
imp 13829 89
imp 718 13830
all 13831
imp 1331 706
imp 667 13833
all 13834
imp 13835 205
imp 13836 89
imp 13837 89
imp 667 13838
imp 13839 89
imp 13840 89
all 13841
imp 13842 89
ind 718
= 59 173
imp 13845 89
all 13846
imp 13847 89
imp 1331 13848
imp 667 13849
all 13850
imp 107 89
imp 13851 13852
imp 13853 89
imp 13854 89
imp 450 13855
imp 13856 89
spec 13841 198 1723
mp 450 1723 12252
= 346 0
imp 13860 89
all 13861
imp 13862 89
spec 186 0 1723
imp 113 667
imp 663 13865
all 13866
spec 130 51 1723
spec 13867 1 13868
spec 13866 0 13869
mp 667 13870 1723
mp 1331 13871 1723
mp 13863 13864 13872
intro 13873
dne 13874
intro 13875
intro 13876
gen 13877
mp 13851 1723 13878
mp 107 13879 6001
intro 13880
mp 13854 13859 13881
intro 13882
mp 13857 13858 13883
intro 13884
mp 13843 13844 13885
= 8 228
imp 13887 89
all 13888
imp 13889 89
imp 13890 706
imp 667 13891
all 13892
imp 911 89
imp 13893 13894
imp 13895 89
imp 13896 89
imp 667 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
* 5 173
= 346 13903
imp 13904 89
all 13905
imp 13906 89
* 17 251
= 59 13908
imp 13909 89
all 13910
imp 13911 89
imp 13819 13912
imp 667 13913
all 13914
= 118 13903
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13915 13920
imp 13921 89
imp 13922 89
imp 13907 13923
imp 13924 89
spec 13900 13487 1723
= 346 173
imp 13927 89
all 13928
imp 13929 89
spec 674 1 1723
spec 673 6 13931
mp 667 13932 1723
spec 450 5 1723
mp 13930 13933 13934
mp 13907 1723 13935
= 1 173
imp 13937 89
= 70 117
imp 13939 89
all 13940
imp 13941 89
= 70 153
imp 13943 89
all 13944
imp 13945 89
imp 13942 13946
spec 687 1 1723
spec 686 5 13948
spec 13947 173 13949
imp 747 374
imp 667 13951
spec 13952 1 1723
mp 667 13953 1723
spec 689 17 11554
spec 214 173 11552
mp 13819 13956 1723
mp 13938 13957 1723
mp 268 13955 13958
mp 702 13954 13959
mp 706 13950 13960
mp 13912 1723 13961
intro 13962
= 64 13903
spec 13910 5 1723
= 2030 13908
subst 1128 1 173 1723 11571
* 1 251
= 256 13968
spec 66 173 1723
spec 13969 5 13970
subst 13966 173 1 13967 13971
mp 13964 13965 13972
intro 13973
mp 13912 1723 13974
intro 13975
mp 13938 13963 13976
intro 13977
dne 13978
intro 13979
intro 13980
gen 13981
mp 13915 1723 13982
= 8 13903
imp 13984 89
all 13985
imp 13986 89
spec 4543 13487 4548
mp 126 13988 1723
spec 697 1 1723
spec 696 6 13990
mp 13930 13991 13934
mp 13987 13989 13992
mp 13919 13983 13993
intro 13994
mp 13922 13936 13995
intro 13996
mp 13925 13926 13997
intro 13998
intro 13999
mp 126 1723 1723
intro 14001
intro 14002
mp 711 1723 14003
intro 14004
dne 14005
mp 126 14000 14006
intro 14007
mp 709 1723 1723
intro 14009
intro 14010
mp 711 1723 14011
intro 14012
dne 14013
mp 709 14008 14014
intro 14015
mp 712 1723 1723
intro 14017
intro 14018
mp 714 1723 14019
intro 14020
dne 14021
mp 712 14016 14022
intro 14023
mp 714 1723 8347
intro 14025
dne 14026
mp 667 14024 14027
intro 14028
mp 715 14029 1723
mp 13902 1723 14030
intro 14031
gen 14032
mp 717 1723 14033
intro 14034
dne 14035
intro 14036
gen 14037
mp 13832 13886 14038
gen 14039
mp 720 13815 14040
intro 14041
+ 9748 1
= 14043 69
imp 14044 89
all 14045
imp 14046 89
= 25 9748
imp 14048 89
all 14049
imp 14050 89
= 118 10553
imp 14052 89
all 14053
imp 14054 89
+ 10553 1
= 14056 5
imp 14057 89
all 14058
imp 14059 89
imp 14060 126
imp 14055 14061
spec 9220 9745 9221
spec 14062 59 14063
= 5 9745
spec 5530 9745 5531
= 1 9748
refl 9745
law 14068
subst 14067 9745 5 9771 14069
mp 14065 14066 14070
mp 14051 14064 14071
= 14056 153
imp 14073 89
all 14074
imp 14075 89
imp 667 14076
imp 11365 14077
= 152 3863
imp 14079 89
all 14080
imp 14081 89
imp 113 14082
imp 5926 14083
all 14084
= 3066 117
imp 14086 89
all 14087
imp 14088 89
= 3829 153
imp 14090 89
all 14091
imp 14092 89
imp 113 14093
imp 14089 14094
all 14095
all 14096
spec 162 5 1723
spec 14097 5 14098
spec 14085 51 14099
spec 14078 1 14100
mp 8382 14101 8384
mp 667 14102 1723
mp 14047 14072 14103
intro 14104
gen 14105
gen 14106
mp 698 14042 14107
intro 14108
+ 3088 1
= 14110 2073
imp 14111 89
all 14112
imp 14113 89
= 3140 18
imp 14115 89
all 14116
imp 14117 89
imp 14118 4541
all 14119
spec 171 5 1723
spec 14120 1 14121
spec 169 51 14122
= 174 2073
imp 14124 89
all 14125
imp 14126 89
= 14110 173
imp 14128 89
all 14129
imp 14130 89
+ 3090 1
= 14132 251
imp 14133 89
all 14134
imp 14135 89
= 14132 5
imp 14137 89
all 14138
imp 14139 89
imp 6017 14140
imp 14136 14141
+ 3127 1
= 14143 17
imp 14144 89
all 14145
imp 14146 89
= 14143 5
imp 14148 89
all 14149
imp 14150 89
imp 113 14151
imp 14147 14152
all 14153
spec 130 2073 1723
spec 14154 6 14155
spec 14142 2070 14156
= 2073 6
imp 12288 14140
spec 115 2073 1723
spec 14159 6 14160
refl 6
law 14162
subst 13937 6 2041 12299 14163
subst 12288 2041 6 14164 12286
mp 14158 14161 14165
mp 14131 14157 14166
= 7 2073
imp 14168 89
all 14169
imp 14170 89
= 419 173
imp 14172 89
all 14173
imp 14174 89
imp 191 6017
imp 14175 14176
spec 8441 198 8442
spec 14177 2070 14178
mp 178 14179 1723
= 198 2070
spec 6025 2070 6026
subst 2074 2070 346 2072 2090
subst 2069 346 2070 14183 2092
mp 14181 14182 14184
mp 14171 14180 14185
mp 14127 14167 14186
mp 14114 14123 14187
intro 14188
gen 14189
gen 14190
mp 691 14109 14191
intro 14192
= 3622 732
imp 14194 89
all 14195
imp 14196 89
* 117 64
= 14198 69
spec 14195 64 1723
* 132 2140
= 14201 1
* 676 5
* 3863 17
= 14204 2030
refl 14203
law 14206
subst 14205 676 17 1723 14207
= 1 14204
spec 11063 1 11064
spec 10594 5 14210
subst 14209 14203 14198 14211 14207
subst 14202 14203 69 14208 14212
mp 14199 14200 14213
intro 14214
mp 14197 1723 14215
intro 14216
gen 14217
mp 679 1723 14218
intro 14219
dne 14220
intro 14221
gen 14222
gen 14223
gen 14224
mp 688 14193 14225
intro 14226
+ 11848 1
= 14228 69
imp 14229 89
all 14230
imp 14231 89
= 346 11848
imp 14233 89
all 14234
imp 14235 89
= 14228 5
imp 14237 89
all 14238
imp 14239 89
imp 14240 667
imp 14236 14241
spec 13867 11848 13868
spec 14242 59 14243
= 51 11848
= 51 1
imp 14246 667
spec 115 51 1723
spec 14247 11848 14248
= 1 11848
refl 11848
law 14251
subst 14250 11848 51 11863 14252
mp 14245 14249 14253
mp 14236 14244 14254
= 14228 153
imp 14256 89
all 14257
imp 14258 89
imp 667 14259
imp 849 14260
= 9275 3863
imp 14262 89
all 14263
imp 14264 89
imp 113 14265
imp 743 14266
all 14267
spec 9290 5 9291
spec 14268 51 14269
spec 14261 1 14270
mp 663 14271 1723
mp 667 14272 1723
mp 14232 14255 14273
intro 14274
intro 14275
gen 14276
gen 14277
mp 675 14227 14278
intro 14279
= 0 354
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 352 14285
imp 14286 89
imp 577 376
all 14288
= 0 389
imp 14290 89
all 14291
imp 14292 89
imp 14293 89
imp 387 14294
imp 14295 89
imp 14289 14296
imp 14289 89
= 0 403
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 402 14303
imp 14304 89
imp 14298 14305
imp 14306 89
imp 14297 14307
imp 14308 89
imp 8418 14309
imp 365 14310
all 14311
all 14312
imp 14287 89
imp 14313 14314
imp 14315 89
imp 14316 89
imp 14287 14317
imp 14318 89
imp 14319 89
all 14320
imp 14321 89
spec 656 0 1723
* 51 0
s 14324
= 346 14325
imp 14326 89
all 14327
imp 14328 89
* 1 14325
+ 14330 0
= 0 14331
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 14329 14336
imp 14337 89
* 173 0
s 14339
= 7 14340
imp 14341 89
all 14342
imp 14343 89
* 1 14340
+ 14345 5
= 0 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14344 14351
imp 14352 89
* 381 0
s 14354
= 380 14355
imp 14356 89
all 14357
imp 14358 89
* 1 14355
+ 14360 6
= 0 14361
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 14359 14366
imp 14367 89
imp 1047 14368
= 7 14355
imp 14370 89
all 14371
imp 14372 89
+ 14360 5
= 0 14374
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
imp 14373 14379
imp 14380 89
imp 1048 14381
imp 14382 89
imp 14369 14383
imp 14384 89
imp 14353 14385
imp 365 14386
all 14387
all 14388
imp 14338 89
imp 14389 14390
imp 14391 89
imp 14392 89
imp 14338 14393
imp 14394 89
spec 14320 0 1723
+ 51 0
= 14397 14325
spec 14327 0 1723
= 14397 1
= 1 14325
= 14325 198
mul0 51
law 14403
refl 14325
law 14405
subst 14402 14324 0 14404 14406
subst 14401 14325 51 14407 14406
add0 51
law 14409
subst 14400 51 14325 14408 14410
mp 14398 14399 14411
intro 14412
mp 14329 1723 14413
* 0 14325
+ 14415 0
= 0 14416
spec 14333 0 1723
= 1 14416
= 14416 1
+ 0 0
add0 0
law 14422
= 14416 2076
= 14415 1
* 0 51
spec 49 51 1723
= 14415 48
refl 14415
law 14429
subst 14428 14325 51 14407 14430
subst 14425 14426 0 14427 14431
refl 14416
law 14433
subst 14424 14415 0 14432 14434
subst 14420 14421 0 14423 14435
subst 14419 14416 0 14436 14434
mp 14417 14418 14437
intro 14438
mp 14335 14414 14439
intro 14440
mp 14338 1723 14441
mp 14389 1723 8454
mp 14338 14443 14441
intro 14444
mp 14392 14442 14445
intro 14446
mp 14395 14396 14447
intro 14448
mp 14322 14323 14449
intro 14450
gen 14451
mp 659 14280 14452
intro 14453
imp 1125 109
imp 6313 14455
all 14456
all 14457
imp 628 14458
all 14459
imp 1979 2547
imp 14461 89
imp 14462 89
imp 361 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 1990 109
imp 14471 14472
all 14473
all 14474
ind 628
imp 2528 196
spec 445 17 1723
spec 14477 1 14478
mp 1990 14479 1723
subst 1128 1 0 14480 11571
spec 14477 5 14478
mp 14471 14482 1723
subst 5529 0 1 14481 14483
intro 14484
intro 14485
gen 14486
gen 14487
mp 14475 14476 14488
= 17 198
imp 6251 14490
imp 6316 5529
imp 14492 89
imp 14491 14493
imp 14494 89
imp 14495 89
imp 4296 14496
imp 14497 89
imp 14498 89
all 14499
imp 4919 89
imp 14501 89
imp 4530 14502
imp 14503 89
imp 14504 89
all 14505
imp 14506 89
imp 4283 14507
imp 485 582
all 14509
imp 14510 199
imp 14510 89
imp 14512 109
imp 14513 89
imp 14511 14514
imp 14515 89
imp 14516 89
imp 5597 14517
imp 14518 89
imp 14519 89
all 14520
imp 14521 89
imp 6329 14522
all 14523
spec 599 117 1723
spec 14524 17 14525
spec 14508 5 14526
mp 6313 14527 1723
imp 4914 14490
imp 4916 5529
imp 14530 89
imp 14529 14531
imp 14532 89
imp 14533 89
imp 4530 14534
imp 14535 89
imp 14536 89
all 14537
imp 4922 199
imp 4924 109
imp 14540 89
imp 14539 14541
imp 14542 89
imp 14543 89
imp 4583 14544
imp 14545 89
imp 14546 89
all 14547
imp 14548 89
imp 4319 14549
imp 2968 562
imp 14551 89
imp 14552 89
imp 361 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 2995 199
imp 2997 109
imp 14563 89
imp 14562 14564
imp 14565 89
imp 14566 89
imp 14561 14567
imp 14568 89
imp 14569 89
all 14570
imp 14571 89
imp 3292 14572
all 14573
spec 599 132 1723
spec 14574 117 14575
spec 14550 5 14576
mp 6240 14577 1723
= 117 17
mp 14530 1723 1723
intro 14580
intro 14581
mp 14532 1723 14582
intro 14583
dne 14584
mp 4916 14585 1723
subst 3646 17 1 14586 3648
= 5293 4558
imp 14588 89
all 14589
imp 14590 89
+ 4563 230
= 17 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 14599 89
imp 4556 14600
imp 14601 89
imp 14602 89
imp 361 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 4583 5529
imp 14611 14612
= 419 4695
imp 14614 89
all 14615
imp 14616 89
+ 4700 117
= 17 14618
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 14617 14623
imp 14624 89
imp 14625 89
imp 4693 14626
imp 14627 89
imp 14628 89
imp 361 14629
imp 14630 89
imp 14631 89
all 14632
imp 14633 89
imp 14634 89
all 14635
imp 14636 89
imp 14637 109
imp 4720 14638
all 14639
spec 14640 5 1723
spec 14613 1 14641
mp 5569 14642 1723
mp 4530 14643 1723
subst 5529 1 17 14587 14644
= 117 6
imp 4914 14646
= 117 5
imp 4916 14648
imp 14649 89
imp 14647 14650
mp 14649 1723 1723
intro 14652
intro 14653
mp 14651 1723 14654
intro 14655
dne 14656
mp 4916 14657 1723
subst 3777 5 17 14645 14658
mp 14579 1723 14659
intro 14660
mp 14529 1723 1723
intro 14662
intro 14663
mp 14532 1723 14664
intro 14665
dne 14666
mp 4914 14667 1723
subst 3646 17 198 14668 3648
= 173 198
subst 14670 5 1 14644 14163
subst 12285 198 17 14669 14671
mp 14647 1723 1723
intro 14673
intro 14674
mp 14651 1723 14675
intro 14676
dne 14677
mp 4914 14678 1723
subst 3777 6 17 14672 14679
mp 14579 1723 14680
intro 14681
mp 4916 14661 14682
intro 14683
dne 14684
intro 14685
mp 14533 1723 1723
intro 14687
intro 14688
mp 14535 1723 14689
intro 14690
dne 14691
mp 14533 14686 14692
intro 14693
mp 4530 1723 1723
intro 14695
intro 14696
mp 14535 1723 14697
intro 14698
dne 14699
mp 4530 14694 14700
intro 14701
mp 14536 14702 1723
mp 14579 1723 14703
intro 14704
gen 14705
mp 14538 14578 14706
intro 14707
dne 14708
intro 14709
mp 14495 1723 1723
intro 14711
intro 14712
mp 14497 1723 14713
intro 14714
dne 14715
mp 14495 14710 14716
intro 14717
mp 4296 1723 1723
intro 14719
intro 14720
mp 14497 1723 14721
intro 14722
dne 14723
mp 4296 14718 14724
intro 14725
mp 14498 14726 1723
mp 37 1723 14727
intro 14728
gen 14729
mp 14500 14528 14730
intro 14731
dne 14732
intro 14733
intro 14734
gen 14735
gen 14736
intro 14737
gen 14738
mp 14460 14489 14739
gen 14740
mp 630 14454 14741
intro 14742
imp 14500 89
= 117 198
imp 4914 14745
= 117 1
imp 4916 14747
imp 14748 89
imp 14746 14749
imp 14750 89
imp 14751 89
imp 4530 14752
imp 14753 89
imp 14754 89
all 14755
imp 14756 89
s 12893
= 7 14758
imp 14759 89
all 14760
imp 14761 89
* 1 14758
+ 14763 5
= 117 14764
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 14762 14769
imp 14770 89
imp 14771 89
all 14772
imp 6630 89
all 14774
imp 14775 89
all 14776
spec 473 5 1723
spec 14777 1 14778
spec 471 117 14779
= 132 198
imp 4922 14781
imp 4924 3777
imp 14783 89
imp 14782 14784
imp 14785 89
imp 14786 89
imp 4583 14787
imp 14788 89
imp 14789 89
all 14790
imp 14791 89
spec 14790 1 1723
= 132 354
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 352 14798
imp 14799 89
= 475 290
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 288 14805
imp 14806 89
= 475 389
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
imp 387 14812
imp 14813 89
imp 1150 14814
= 475 403
imp 14816 89
all 14817
imp 14818 89
imp 14819 89
imp 402 14820
imp 14821 89
imp 1152 14822
imp 14823 89
imp 14815 14824
imp 14825 89
imp 14807 14826
imp 1208 14827
all 14828
all 14829
= 174 1213
imp 14831 89
all 14832
imp 14833 89
+ 1218 17
= 132 14835
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 14834 14840
imp 14841 89
imp 14842 89
imp 14830 14843
imp 14844 89
imp 14845 89
imp 14800 14846
imp 14847 89
imp 14848 89
all 14849
imp 14850 89
spec 4528 17 1723
= 346 6709
imp 14853 89
all 14854
imp 14855 89
+ 6714 0
= 117 14857
imp 14858 89
all 14859
imp 14860 89
imp 14861 89
imp 14856 14862
imp 14863 89
* 381 132
s 14865
= 380 14866
imp 14867 89
all 14868
imp 14869 89
* 1 14866
+ 14871 6
= 230 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14870 14877
imp 14878 89
imp 536 14879
= 7 14866
imp 14881 89
all 14882
imp 14883 89
+ 14871 5
= 230 14885
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
imp 14884 14890
imp 14891 89
imp 538 14892
imp 14893 89
imp 14880 14894
imp 14895 89
imp 1020 14896
imp 529 14897
all 14898
all 14899
imp 14900 14772
imp 14901 89
imp 14902 89
imp 14864 14903
imp 14904 89
spec 14849 5 1723
mp 14864 1723 1723
= 419 2725
imp 14908 89
all 14909
imp 14910 89
* 1054 230
s 14912
= 380 14913
imp 14914 89
all 14915
imp 14916 89
* 1 14913
+ 14918 6
= 475 14919
imp 14920 89
all 14921
imp 14922 89
imp 14923 89
imp 14917 14924
imp 14925 89
imp 4969 14926
= 7 14913
imp 14928 89
all 14929
imp 14930 89
+ 14918 5
= 475 14932
imp 14933 89
all 14934
imp 14935 89
imp 14936 89
imp 14931 14937
imp 14938 89
imp 4971 14939
imp 14940 89
imp 14927 14941
imp 14942 89
imp 7726 14943
imp 14911 14944
* 381 475
s 14946
= 380 14947
imp 14948 89
all 14949
imp 14950 89
* 1 14947
+ 14952 6
= 366 14953
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
imp 14951 14958
imp 14959 89
imp 1665 14960
= 7 14947
imp 14962 89
all 14963
imp 14964 89
+ 14952 5
= 366 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
imp 14965 14971
imp 14972 89
imp 1667 14973
imp 14974 89
imp 14961 14975
imp 14976 89
imp 878 14977
imp 2908 14978
all 14979
spec 14980 5 1723
spec 14945 1 14981
imp 7963 6017
imp 8226 14983
spec 8441 475 8442
spec 14984 476 14985
mp 529 14986 1723
spec 107 475 1723
mp 4686 14987 14988
mp 1094 14982 14989
mp 1020 14990 1723
intro 14991
intro 14992
gen 14993
gen 14994
mp 14900 1723 14995
mp 14771 14996 1723
intro 14997
mp 14902 14907 14998
intro 14999
mp 14905 14906 15000
intro 15001
mp 14851 14852 15002
intro 15003
mp 4530 1723 15004
* 1098 17
s 15006
= 380 15007
imp 15008 89
all 15009
imp 15010 89
* 1 15007
+ 15012 6
= 117 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15011 15018
imp 15019 89
= 229 15007
imp 15021 89
all 15022
imp 15023 89
+ 15012 132
= 117 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15024 15030
imp 15031 89
* 2818 117
s 15033
= 5293 15034
imp 15035 89
all 15036
imp 15037 89
* 1 15034
+ 15039 230
= 132 15040
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 15038 15045
imp 15046 89
= 7 15034
imp 15048 89
all 15049
imp 15050 89
+ 15039 5
= 132 15052
imp 15053 89
all 15054
imp 15055 89
imp 15056 89
imp 15051 15057
imp 15058 89
imp 15059 3777
imp 15047 15060
* 2912 132
s 15062
= 174 15063
imp 15064 89
all 15065
imp 15066 89
* 1 15063
+ 15068 17
= 230 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 15067 15074
imp 15075 89
= 7 15063
imp 15077 89
all 15078
imp 15079 89
+ 15068 5
= 230 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15080 15086
imp 15087 89
imp 15088 109
imp 15076 15089
all 15090
imp 7726 109
imp 7714 15092
all 15093
all 15094
= 366 319
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 317 15100
imp 15101 89
= 366 331
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 330 15107
imp 15108 89
imp 15109 109
imp 15102 15110
all 15111
all 15112
all 15113
spec 344 17 1723
spec 15114 5 15115
spec 15095 228 15116
spec 15091 117 15117
spec 15061 198 15118
mp 15032 15119 1723
imp 4914 15020
= 7 15007
imp 15122 89
all 15123
imp 15124 89
+ 15012 5
= 117 15126
imp 15127 89
all 15128
imp 15129 89
imp 15130 89
imp 15125 15131
imp 15132 89
imp 4916 15133
imp 15134 89
imp 15121 15135
= 5293 231
imp 15137 89
all 15138
imp 15139 89
= 7505 476
imp 15141 89
all 15142
imp 15143 89
* 476 117
s 15145
= 7 15146
imp 15147 89
all 15148
imp 15149 89
* 1 15146
+ 15151 5
= 132 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15150 15157
imp 15158 89
= 380 15034
imp 15160 89
all 15161
imp 15162 89
+ 15039 6
= 132 15164
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
imp 15163 15169
imp 15170 89
imp 4922 15171
imp 4924 15059
imp 15173 89
imp 15172 15174
imp 15175 89
imp 15159 15176
imp 15144 15177
imp 1094 14897
all 15179
spec 15180 132 1723
spec 15178 1 15181
spec 97 228 1723
mp 15140 15182 15183
mp 14771 15184 1723
mp 15121 1723 1723
intro 15186
intro 15187
mp 15136 15185 15188
intro 15189
dne 15190
mp 4914 15191 1723
mp 15020 15120 15192
intro 15193
mp 14746 1723 15194
spec 15061 1 15118
mp 15032 15196 1723
mp 15134 1723 1723
intro 15198
intro 15199
mp 15136 15185 15200
intro 15201
dne 15202
mp 4916 15203 1723
mp 15133 15197 15204
intro 15205
mp 14748 15195 15206
intro 15207
mp 14751 15005 15208
intro 15209
mp 14754 14793 15210
intro 15211
mp 14792 1723 15212
intro 15213
gen 15214
mp 14773 14780 15215
intro 15216
dne 15217
intro 15218
mp 513 1723 1723
intro 15220
intro 15221
mp 515 1723 15222
intro 15223
dne 15224
mp 513 15219 15225
intro 15226
mp 497 1723 1723
intro 15228
intro 15229
mp 515 1723 15230
intro 15231
dne 15232
mp 497 15227 15233
intro 15234
mp 516 1723 1723
intro 15236
intro 15237
mp 518 1723 15238
intro 15239
dne 15240
mp 516 15235 15241
intro 15242
mp 518 1723 7459
intro 15244
dne 15245
mp 361 15243 15246
intro 15247
mp 519 15248 1723
mp 14757 1723 15249
intro 15250
gen 15251
mp 521 1723 15252
intro 15253
dne 15254
mp 14744 1723 15255
intro 15256
gen 15257
mp 524 1723 15258
intro 15259
dne 15260
intro 15261
gen 15262
gen 15263
gen 15264
mp 600 14743 15265
intro 15266
imp 306 89
all 15268
+ 826 5
= 15270 17
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 330 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
spec 462 2139 1723
spec 15280 17 15281
imp 338 89
all 15283
imp 15284 89
spec 15283 1 1723
= 15270 230
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 330 15291
imp 15292 89
imp 15293 338
* 756 1
+ 15295 5
= 15296 475
imp 15297 89
all 15298
imp 15299 89
imp 15300 89
imp 6489 15301
imp 15302 89
imp 15303 6498
all 15304
= 299 366
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 288 15310
imp 15311 89
= 366 290
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
imp 288 15317
imp 15318 89
imp 15312 15319
all 15320
all 15321
spec 467 117 1723
spec 15322 17 15323
spec 15305 5 15324
spec 15294 1 15325
mp 306 15326 1723
mp 297 15286 15327
intro 15328
mp 15285 1723 15329
intro 15330
gen 15331
mp 15269 15282 15332
intro 15333
dne 15334
gen 15335
gen 15336
gen 15337
mp 474 15267 15338
intro 15339
mp 288 1723 1723
intro 15341
intro 15342
mp 305 1723 15343
intro 15344
dne 15345
mp 288 1723 15346
mp 303 1723 1723
intro 15348
intro 15349
mp 305 1723 15350
intro 15351
dne 15352
spec 321 1 1723
= 230 1
+ 9160 17
= 15356 42
= 826 318
spec 66 284 1723
spec 15358 1 15359
refl 299
law 15361
subst 15357 298 289 15360 15362
= 1 15356
subst 15364 299 132 1723 15362
subst 15355 299 290 15363 15365
mp 291 15354 15366
intro 15367
mp 323 1723 15368
intro 15369
gen 15370
mp 302 15353 15371
intro 15372
dne 15373
mp 294 15347 15374
intro 15375
intro 15376
gen 15377
gen 15378
gen 15379
gen 15380
mp 468 15340 15381
intro 15382
= 269 173
imp 15384 89
all 15385
imp 15386 89
imp 15387 89
imp 268 15388
imp 15389 89
imp 15390 89
all 15391
imp 15392 89
imp 461 15393
all 15394
= 7 173
imp 15396 89
all 15397
imp 15398 89
+ 13025 5
= 15400 0
imp 15401 89
all 15402
imp 15403 89
imp 15404 89
imp 15399 15405
imp 15406 89
imp 15407 89
all 15408
imp 15409 89
ind 461
+ 58 0
= 15412 0
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 450 15417
imp 15418 89
spec 15408 0 1723
* 198 0
+ 15421 0
= 15422 0
spec 15414 0 1723
* 6 0
+ 15425 0
= 15426 1
mul0 198
law 15428
add0 15421
law 15430
subst 15427 15421 0 15429 15431
mp 15423 15424 15432
intro 15433
mp 15416 13859 15434
intro 15435
mp 15419 15420 15436
intro 15437
mp 15410 15411 15438
+ 239 5
= 15440 251
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
imp 11344 15445
imp 15446 89
imp 15447 89
all 15448
imp 15449 89
mp 455 1723 1723
intro 15451
intro 15452
mp 457 1723 15453
intro 15454
dne 15455
+ 12436 5
= 15457 228
imp 15458 89
all 15459
imp 15460 89
imp 15461 89
imp 11430 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
= 6 251
imp 15468 89
= 6748 228
imp 15470 89
all 15471
imp 15472 89
+ 239 173
= 15474 251
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
spec 15465 6 1723
imp 12285 89
= 1055 5
imp 15484 89
all 15485
imp 15486 89
imp 15483 15487
imp 6017 15488
spec 215 6 1723
spec 15489 251 15490
mp 8390 15491 1723
mp 15469 15492 1723
mp 15473 1723 15493
+ 256 6
= 15495 173
spec 15476 1 1723
+ 236 173
= 15498 1
s 269
+ 236 17
s 15501
= 15502 198
refl 15500
law 15504
subst 15503 269 17 1723 15505
addS 256 5
law 15507
subst 15499 15500 173 15506 15508
mp 15496 15497 15509
intro 15510
mp 15478 15494 15511
intro 15512
mp 15481 15482 15513
intro 15514
mp 15467 1723 15515
intro 15516
+ 239 0
= 15518 251
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
imp 9264 15523
imp 15524 89
spec 15465 0 1723
spec 450 117 1723
mp 9264 1723 15527
* 251 198
+ 15529 0
= 15530 173
spec 15520 198 1723
* 228 6
+ 15533 0
= 15534 1
+ 256 251
+ 236 228
= 15537 1
+ 64 1
+ 64 173
= 15539 15540
= 1 228
subst 13937 6 251 1723 14163
refl 251
law 15544
subst 15542 251 6 15543 15545
+ 58 6
refl 15547
law 15548
subst 15541 6 251 15546 15549
subst 15538 15495 173 15509 15550
mulS 251 1
law 15552
add0 15529
law 15554
subst 15535 15529 15536 15553 15555
subst 15535 15536 173 15551 15556
mp 15531 15532 15557
intro 15558
mp 15522 15528 15559
intro 15560
mp 15525 15526 15561
intro 15562
mp 15467 1723 15563
intro 15564
mp 15469 15517 15565
intro 15566
dne 15567
mp 15467 1723 15568
intro 15569
gen 15570
mp 454 15456 15571
intro 15572
dne 15573
intro 15574
mp 268 1723 1723
intro 15576
intro 15577
mp 457 1723 15578
intro 15579
dne 15580
mp 268 15575 15581
mp 15450 1723 15582
intro 15583
gen 15584
mp 460 1723 15585
intro 15586
dne 15587
intro 15588
gen 15589
mp 15395 15439 15590
gen 15591
mp 463 15383 15592
intro 15593
imp 102 450
spec 180 0 1723
spec 15595 1 15596
mp 102 15597 4026
gen 15598
mp 451 15594 15599
intro 15600
= 5 0
= 229 6709
imp 15603 89
all 15604
imp 15605 89
+ 6714 132
= 117 15607
imp 15608 89
all 15609
imp 15610 89
imp 15611 89
imp 15606 15612
imp 15613 89
imp 6722 14747
imp 15614 15615
= 174 6672
imp 15617 89
all 15618
imp 15619 89
+ 6677 17
= 132 15621
imp 15622 89
all 15623
imp 15624 89
imp 15625 89
imp 15620 15626
imp 15627 89
= 7 6672
imp 15629 89
all 15630
imp 15631 89
+ 6677 5
= 132 15633
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 15632 15638
imp 15639 89
imp 15640 109
imp 15628 15641
all 15642
= 475 319
imp 15644 89
all 15645
imp 15646 89
imp 15647 89
imp 317 15648
imp 15649 89
= 475 331
imp 15651 89
all 15652
imp 15653 89
imp 15654 89
imp 330 15655
imp 15656 89
imp 15657 109
imp 15650 15658
all 15659
all 15660
all 15661
spec 344 5 1723
spec 15662 1 15663
spec 342 0 15664
spec 15643 17 15665
spec 15616 0 15666
mp 431 15667 1723
mp 361 15668 1723
intro 15669
mp 431 1723 1723
intro 15671
intro 15672
mp 433 1723 15673
intro 15674
dne 15675
mp 431 15670 15676
intro 15677
mp 418 1723 1723
intro 15679
intro 15680
mp 433 1723 15681
intro 15682
dne 15683
mp 418 15678 15684
intro 15685
mp 434 1723 1723
intro 15687
intro 15688
mp 436 1723 15689
intro 15690
dne 15691
mp 434 15686 15692
intro 15693
mp 436 1723 7459
intro 15695
dne 15696
mp 361 15694 15697
intro 15698
mp 437 15699 1723
mp 3640 1723 15700
intro 15701
gen 15702
mp 439 1723 15703
intro 15704
dne 15705
mp 15602 1723 15706
intro 15707
gen 15708
mp 442 1723 15709
intro 15710
dne 15711
intro 15712
gen 15713
gen 15714
mp 446 15601 15715
intro 15716
+ 826 17
= 15718 230
imp 15719 89
all 15720
imp 15721 89
imp 15722 89
imp 317 15723
imp 15724 89
+ 9316 117
= 15726 475
imp 15727 89
all 15728
imp 15729 89
imp 15730 89
imp 9141 15731
imp 15732 89
= 7 2004
imp 15734 89
all 15735
imp 15736 89
+ 9316 5
= 15738 475
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 15737 15743
imp 15744 89
imp 15745 5529
imp 15733 15746
+ 9328 17
= 15748 366
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
imp 8531 15753
imp 15754 89
= 7 8527
imp 15756 89
all 15757
imp 15758 89
+ 9328 5
= 15760 366
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
imp 15759 15765
imp 15766 89
imp 15767 109
imp 15755 15768
all 15769
= 257 481
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
imp 255 15775
imp 15776 89
= 269 481
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 268 15782
imp 15783 89
imp 15784 109
imp 15777 15785
all 15786
all 15787
spec 281 132 1723
spec 15788 283 15789
spec 15770 5 15790
spec 15747 1 15791
+ 8501 5
= 475 15793
imp 15794 89
all 15795
imp 15796 89
imp 15797 89
imp 15737 15798
imp 15799 89
imp 15800 15745
+ 9350 5
= 15802 366
imp 15803 89
all 15804
imp 15805 89
imp 15806 89
imp 869 15807
imp 15808 89
imp 878 15809
all 15810
= 481 290
imp 15812 89
all 15813
imp 15814 89
imp 15815 89
imp 288 15816
imp 15817 89
= 299 481
imp 15819 89
all 15820
imp 15821 89
imp 15822 89
imp 288 15823
imp 15824 89
imp 15818 15825
all 15826
all 15827
spec 310 132 1723
spec 15828 117 15829
spec 15811 17 15830
spec 15801 5 15831
mp 326 15832 1723
mp 15725 15792 15833
spec 15801 1 15831
mp 338 15835 1723
mp 15293 15834 15836
intro 15837
intro 15838
gen 15839
gen 15840
gen 15841
gen 15842
gen 15843
mp 345 15717 15844
intro 15845
mp 296 1723 15343
intro 15847
dne 15848
mp 288 1723 15849
spec 15720 1 1723
= 15356 1
subst 15852 290 132 9080 15363
mp 300 15851 15853
intro 15854
mp 15722 1723 15855
intro 15856
gen 15857
mp 293 9070 15858
intro 15859
dne 15860
mp 303 15850 15861
intro 15862
intro 15863
gen 15864
gen 15865
gen 15866
gen 15867
mp 311 15846 15868
intro 15869
imp 241 89
all 15871
= 237 15501
= 3383 2044
= 132 117
imp 15874 15875
= 3067 13
= 230 5
imp 15877 15878
all 15879
spec 46 117 1723
spec 15880 17 15881
spec 15876 236 15882
+ 12893 132
= 15884 1
= 475 1
+ 12436 117
+ 12893 117
= 15887 15888
imp 702 5529
imp 126 15890
spec 219 5 1723
spec 15891 1 15892
= 419 231
imp 15894 89
all 15895
imp 15896 89
= 229 476
imp 15898 89
all 15899
imp 15900 89
+ 547 117
= 15902 475
+ 12436 132
= 15904 475
imp 15905 209
imp 15903 15906
imp 15901 15907
= 5293 1090
imp 15909 89
all 15910
imp 15911 89
+ 1212 132
= 15913 366
* 476 1
+ 15915 230
= 15916 366
imp 15917 209
imp 15914 15918
imp 15912 15919
all 15920
= 7505 2725
imp 15922 89
all 15923
imp 15924 89
+ 2877 230
= 15926 481
* 1090 1
+ 15928 17
= 15929 481
imp 15930 209
imp 15927 15931
imp 15925 15932
all 15933
all 15934
= 229 2904
imp 15936 89
all 15937
imp 15938 89
+ 4557 117
= 15940 530
* 2725 1
+ 15942 17
= 15943 530
imp 15944 209
imp 15941 15945
imp 15939 15946
all 15947
all 15948
all 15949
= 237 1144
= 240 1144
imp 15952 209
imp 15951 15953
imp 235 15954
all 15955
all 15956
all 15957
all 15958
spec 249 230 1723
spec 15959 132 15960
spec 15950 17 15961
spec 15935 117 15962
spec 15921 1 15963
spec 15908 5 15964
mp 15897 15965 1723
mp 241 15966 1723
mp 238 15967 1723
mp 113 15893 15968
= 5293 476
imp 15970 89
all 15971
imp 15972 89
= 15884 475
= 15887 475
imp 15975 702
imp 15974 15976
imp 15973 15977
= 7505 1090
imp 15979 89
all 15980
imp 15981 89
+ 1212 230
= 15983 366
+ 15915 132
= 15985 366
imp 15986 209
imp 15984 15987
imp 15982 15988
all 15989
= 7196 2725
imp 15991 89
all 15992
imp 15993 89
+ 2877 475
= 15995 481
imp 15996 15931
imp 15994 15997
all 15998
all 15999
spec 15950 117 15961
spec 16000 17 16001
spec 15990 5 16002
spec 15978 1 16003
mp 235 16004 1723
mp 238 16005 1723
mp 241 16006 1723
mp 209 15969 16007
subst 2765 5 1 16008 3020
subst 1128 1 5 16009 11571
refl 15501
law 16011
subst 15889 5 1 16010 16012
= 1 15902
refl 240
law 16015
subst 16014 240 230 1723 16016
subst 15886 240 15501 16013 16017
subst 15885 230 15501 16018 1723
mp 15873 15883 16019
mp 14579 1723 16020
intro 16021
gen 16022
mp 15872 1723 16023
intro 16024
dne 16025
mp 37 1723 16026
intro 16027
gen 16028
mp 260 1723 16029
intro 16030
dne 16031
intro 16032
mp 273 1723 1723
intro 16034
intro 16035
mp 275 1723 16036
intro 16037
dne 16038
mp 273 16033 16039
intro 16040
mp 275 1723 15578
intro 16042
dne 16043
mp 268 16041 16044
intro 16045
mp 276 16046 1723
intro 16047
mp 261 1723 1723
intro 16049
intro 16050
mp 263 1723 16051
intro 16052
dne 16053
mp 261 16048 16054
intro 16055
mp 255 1723 1723
intro 16057
intro 16058
mp 263 1723 16059
intro 16060
dne 16061
mp 255 16056 16062
intro 16063
mp 264 16064 1723
intro 16065
intro 16066
gen 16067
gen 16068
gen 16069
gen 16070
mp 282 15870 16071
intro 16072
s 15884
+ 16074 1
= 16075 15884
imp 16076 89
all 16077
imp 16078 89
spec 186 237 1723
+ 15902 1
= 16081 15884
imp 16082 89
all 16083
imp 16084 89
= 16075 15902
imp 16086 89
all 16087
imp 16088 89
+ 15145 230
s 16090
+ 16091 1
* 476 17
+ 16093 132
= 16092 16094
imp 16095 89
all 16096
imp 16097 89
+ 16094 1
= 16099 5
imp 16100 89
all 16101
imp 16102 89
= 16092 5
imp 16104 89
all 16105
imp 16106 89
imp 16103 16107
imp 16098 16108
* 1090 132
+ 16110 475
s 16111
+ 16112 1
= 16113 17
imp 16114 89
all 16115
imp 16116 89
= 16113 5
imp 16118 89
all 16119
imp 16120 89
imp 113 16121
imp 16117 16122
all 16123
s 237
spec 130 16125 1723
spec 16124 240 16126
spec 16109 237 16127
+ 12893 231
+ 16129 1
= 16130 15902
imp 16131 89
all 16132
imp 16133 89
= 16075 16129
imp 16135 89
all 16136
imp 16137 89
+ 15145 476
= 16092 16139
imp 16140 89
all 16141
imp 16142 89
+ 16139 1
= 16144 5
imp 16145 89
all 16146
imp 16147 89
imp 16148 16107
imp 16143 16149
spec 16124 15537 16126
spec 16150 240 16151
+ 12893 228
+ 16153 1
= 16154 16129
imp 16155 89
all 16156
imp 16157 89
= 16075 16153
imp 16159 89
all 16160
imp 16161 89
+ 15145 231
= 16092 16163
imp 16164 89
all 16165
imp 16166 89
+ 16163 1
= 16168 5
imp 16169 89
all 16170
imp 16171 89
imp 16172 16107
imp 16167 16173
+ 236 251
spec 16124 16175 16126
spec 16174 15537 16176
= 16125 16175
= 16074 1
imp 16179 16107
spec 115 16125 1723
spec 16180 16175 16181
= 1 16153
addS 236 117
law 16184
refl 16175
law 16186
subst 16183 16175 16125 16185 16187
mp 16178 16182 16188
mp 16162 16177 16189
+ 12893 1
= 16191 12893
imp 16192 89
all 16193
imp 16194 89
+ 15145 1
= 16196 15145
imp 16197 89
all 16198
imp 16199 89
= 5293 5
imp 16201 89
all 16202
imp 16203 89
+ 15145 5
= 16168 16205
imp 16206 89
all 16207
imp 16208 89
imp 16204 16209
imp 16200 16210
+ 16110 1
= 16212 16110
imp 16213 89
all 16214
imp 16215 89
+ 16110 17
+ 16217 1
+ 16110 5
= 16218 16219
imp 16220 89
all 16221
imp 16222 89
imp 113 16223
imp 16216 16224
all 16225
+ 7310 1
= 16227 117
imp 16228 89
all 16229
imp 16230 89
+ 7310 17
+ 16232 1
= 16233 140
imp 16234 89
all 16235
imp 16236 89
imp 113 16237
imp 16231 16238
all 16239
all 16240
spec 149 236 1723
spec 16241 236 16242
spec 16226 251 16243
spec 16211 228 16244
spec 97 236 1723
mp 16195 16245 16246
mp 235 16247 1723
mp 16158 16190 16248
mp 16138 16152 16249
+ 547 1
= 16251 15902
imp 16252 89
all 16253
imp 16254 89
= 16130 547
imp 16256 89
all 16257
imp 16258 89
= 16144 16093
imp 16260 89
all 16261
imp 16262 89
+ 16093 1
= 16264 5
imp 16265 89
all 16266
imp 16267 89
imp 16268 16148
imp 16263 16269
+ 16110 1090
+ 16271 1
= 16272 17
imp 16273 89
all 16274
imp 16275 89
= 16272 5
imp 16277 89
all 16278
imp 16279 89
imp 113 16280
imp 16276 16281
all 16282
spec 130 15537 1723
spec 16283 239 16284
spec 16270 240 16285
* 231 173
+ 16287 1
= 16288 547
imp 16289 89
all 16290
imp 16291 89
= 16130 16287
imp 16293 89
all 16294
imp 16295 89
* 476 251
= 16144 16297
imp 16298 89
all 16299
imp 16300 89
+ 16297 1
= 16302 5
imp 16303 89
all 16304
imp 16305 89
imp 16306 16148
imp 16301 16307
spec 16283 15533 16284
spec 16308 239 16309
= 15537 15533
= 16129 1
imp 16312 16148
spec 115 15537 1723
spec 16313 15533 16314
= 1 16287
mulS 228 5
law 16317
refl 15533
law 16319
subst 16316 15533 15537 16318 16320
mp 16311 16315 16321
mp 16296 16310 16322
= 16302 1212
imp 16324 89
all 16325
imp 16326 89
imp 6017 16327
imp 15144 16328
= 7196 1090
imp 16330 89
all 16331
imp 16332 89
* 1090 17
+ 16334 1
= 16335 2877
imp 16336 89
all 16337
imp 16338 89
imp 113 16339
imp 16333 16340
all 16341
= 7209 117
imp 16343 89
all 16344
imp 16345 89
* 2725 17
+ 16347 1
= 16348 153
imp 16349 89
all 16350
imp 16351 89
imp 113 16352
imp 16346 16353
all 16354
all 16355
spec 162 228 1723
spec 16356 228 16357
spec 16342 6 16358
spec 16329 1 16359
mp 15140 16360 15183
mp 191 16361 1723
mp 16292 16323 16362
mp 16259 16286 16363
= 240 240
spec 16253 17 1723
mp 16365 16366 16016
intro 16367
mp 16255 16364 16368
mp 16134 16250 16369
mp 16089 16128 16370
= 240 237
= 15902 1
imp 16373 16103
spec 115 240 1723
spec 16374 237 16375
= 1 15884
refl 237
law 16378
subst 16377 237 230 1723 16379
subst 16373 230 237 16380 1723
mp 16372 16376 16381
mp 16085 16371 16382
mp 16079 16080 16383
intro 16384
imp 209 89
spec 226 1 1723
spec 225 5 16387
mp 16386 16388 1723
mp 191 16385 16389
intro 16390
dne 16391
intro 16392
intro 16393
intro 16394
gen 16395
gen 16396
gen 16397
gen 16398
gen 16399
gen 16400
mp 250 16073 16401
intro 16402
imp 1128 89
spec 214 5 11552
mp 209 16405 3921
subst 1128 1 5 1723 11571
mp 109 5532 16407
mp 113 1723 16408
intro 16409
mp 16404 16406 16410
intro 16411
gen 16412
gen 16413
mp 227 16403 16414
intro 16415
spec 8441 1 8442
spec 6019 5 16417
spec 7093 1 7094
mp 113 16419 1723
mp 192 16420 1723
mp 191 16418 16421
mp 209 16422 1723
mp 8427 8428 16423
intro 16424
dne 16425
intro 16426
intro 16427
gen 16428
gen 16429
mp 220 16416 16430
intro 16431
mp 197 13802 1723
= 229 117
imp 16434 89
all 16435
imp 16436 89
spec 16435 1 1723
+ 228 5
= 16439 1
= 1 138
refl 140
law 16442
subst 16441 140 17 1723 16443
subst 3646 17 140 16444 3648
= 16439 133
+ 3060 1
+ 3115 5
= 16448 1
+ 3115 1
= 16450 3391
spec 11723 117 11724
spec 16451 1 16452
subst 16449 3118 3375 3389 16453
= 16439 13
refl 419
law 16456
subst 16455 251 3060 10725 16457
subst 16440 16447 3375 16454 16458
subst 16440 3375 3372 3406 16459
subst 16446 198 5 13042 16460
subst 16440 140 17 16445 16461
mp 4905 16438 16462
intro 16463
mp 16437 1723 16464
intro 16465
gen 16466
mp 201 16433 16467
intro 16468
dne 16469
mp 4908 1723 16470
intro 16471
= 117 118
subst 16473 0 1 13808 2627
subst 14747 25 5 1723 16474
mp 37 1723 16475
intro 16476
dne 16477
mp 4908 1723 16478
intro 16479
mp 197 16472 16480
intro 16481
dne 16482
mp 4908 1723 16483
intro 16484
gen 16485
mp 112 1723 16486
intro 16487
dne 16488
intro 16489
intro 16490
gen 16491
gen 16492
mp 216 16432 16493
intro 16494
imp 191 89
= 8 173
imp 16497 89
all 16498
imp 16499 89
imp 16496 16500
all 16501
imp 211 16502
all 16503
imp 102 89
imp 16505 1331
all 16506
ind 211
mp 102 1723 4026
intro 16509
dne 16510
intro 16511
gen 16512
mp 16507 16508 16513
= 25 251
imp 16515 89
all 16516
imp 16517 89
spec 179 17 6055
imp 13894 747
spec 16520 1 1723
mp 126 5042 1723
subst 4912 198 5 13042 16522
mp 4908 1723 16523
intro 16524
mp 710 16521 16525
mp 702 16519 16526
subst 13890 198 5 13042 16527
mp 16518 1723 16528
intro 16529
gen 16530
mp 201 16433 16531
intro 16532
dne 16533
mp 16500 1723 16534
intro 16535
spec 102 6 1723
subst 13819 0 1 13808 16537
mp 16500 1723 16538
intro 16539
mp 197 16536 16540
intro 16541
dne 16542
intro 16543
gen 16544
intro 16545
gen 16546
mp 16504 16514 16547
mp 212 16495 16548
intro 16549
= 198 0
imp 16551 89
= 6 198
imp 16553 89
all 16554
imp 16555 89
imp 16552 16556
imp 203 16557
all 16558
= 0 0
imp 16560 89
= 0 198
imp 16562 89
all 16563
imp 16564 89
imp 16561 16565
ind 203
refl 0
law 16568
mp 16560 1723 16569
intro 16570
dne 16571
intro 16572
mp 16566 16567 16573
spec 16554 1 1723
mp 6024 16575 6029
intro 16576
intro 16577
intro 16578
gen 16579
mp 16559 16574 16580
mp 204 16550 16581
intro 16582
mp 191 16418 1723
spec 114 5 5639
subst 2765 5 1 1723 3020
mp 1128 16585 16586
mp 209 16584 16587
mp 8427 8428 16588
intro 16589
intro 16590
gen 16591
gen 16592
mp 195 16583 16593
intro 16594
nz 1
law 16596
+ 5 198
= 16598 2078
+ 1 6
= 16600 2076
= 6 0
imp 16601 16602
+ 1 173
= 16604 13
= 173 5
imp 16605 16606
all 16607
spec 46 198 1723
spec 16608 0 16609
spec 16603 5 16610
+ 17 6
= 16612 1
subst 12270 5 2078 2633 1723
+ 17 2041
= 16615 1
+ 17 346
= 16617 12279
spec 9989 51 9990
spec 16618 1 16619
subst 16616 3413 12267 12277 16620
= 16612 25
refl 16598
law 16623
subst 16622 198 346 2092 16624
subst 16613 3412 12267 16621 16625
subst 16613 12267 7 12304 16626
subst 16613 7 2078 16614 16627
mp 16599 16611 16628
mp 16551 16597 16629
mp 89 1723 16630
intro 16631
gen 16632
mp 184 1723 16633
intro 16634
dne 16635
intro 16636
gen 16637
mp 187 16595 16638
intro 16639
spec 14173 1 1723
+ 251 5
= 16642 198
= 1 140
refl 25
law 16645
subst 16644 25 5 1723 16646
subst 2765 5 25 16647 3020
= 16642 1
+ 51 42
s 25
s 140
= 1 16652
= 16652 1
+ 42 51
+ 5 117
+ 16656 51
= 16657 1
+ 1 3058
spec 3414 17 3416
+ 1 3088
+ 5 3090
= 16662 8
refl 16661
law 16664
subst 16663 3088 3058 3089 16665
+ 16656 1
= 16667 9987
spec 22 17 3427
spec 16668 51 16669
subst 16658 16661 16659 16666 16670
subst 16658 16659 16650 16660 16671
s 42
= 1 16657
+ 42 0
s 16675
+ 16656 0
s 16677
= 16678 198
add0 42
law 16680
refl 16676
law 16682
subst 16679 16675 42 16681 16683
addS 42 0
law 16685
subst 16658 16676 16673 16684 16686
refl 16655
law 16688
subst 16674 16655 16673 16687 16689
= 16652 198
spec 2045 1 2046
refl 16651
law 16693
subst 16691 25 42 16692 16694
subst 16654 16673 16655 16690 16695
subst 16654 16655 16650 16672 16696
subst 16653 16651 16650 16697 16694
+ 3060 5
= 16699 1
+ 51 140
= 16701 346
refl 12279
law 16703
subst 16702 25 42 16692 16704
= 16447 3118
spec 11723 17 11724
spec 16706 1 16707
subst 16700 12279 16650 16705 16708
= 16642 13
refl 174
law 16711
subst 16710 173 3058 3105 16712
subst 16649 12278 16650 16709 16713
subst 16649 16650 16651 16698 16714
subst 16643 25 5 16648 16715
mp 175 16641 16716
intro 16717
mp 14175 1723 16718
intro 16719
gen 16720
mp 112 1723 16721
intro 16722
dne 16723
intro 16724
gen 16725
gen 16726
mp 181 16640 16727
intro 16728
spec 135 1 1723
+ 118 5
= 16731 18
= 3140 118
= 3139 117
imp 16733 16734
= 7880 8
= 5283 5
imp 16736 16737
all 16738
spec 40 118 1723
spec 16739 17 16740
spec 16735 5 16741
+ 3139 17
= 16743 1
+ 1 16656
+ 138 5
= 1 16746
= 16746 1
+ 3053 5
= 16749 1
+ 5 2044
spec 32 117 10005
+ 17 3139
= 16753 25
refl 9987
law 16755
subst 16754 118 2044 3386 16756
+ 3053 1
+ 17 133
= 16758 16759
spec 9652 117 9653
spec 16760 1 16761
subst 16750 9987 16751 16757 16762
subst 16750 16751 16745 16752 16763
= 16746 13
spec 3384 5 3385
refl 164
law 16767
subst 16765 140 16656 16766 16768
subst 16748 16667 16745 16764 16769
subst 16747 164 16745 16770 16768
+ 2044 5
+ 3408 17
= 16773 1
+ 1 140
+ 5 138
= 16776 8
refl 16775
law 16778
subst 16777 140 16656 16766 16779
spec 3426 5 3428
subst 16774 16775 16745 16780 16781
= 16743 42
refl 16731
law 16784
subst 16783 118 2044 3386 16785
subst 16744 16772 16745 16782 16786
subst 16744 16745 164 16771 16787
subst 16744 164 18 1723 16788
mp 16732 16742 16789
mp 119 16730 16790
intro 16791
mp 137 1723 16792
intro 16793
gen 16794
mp 167 1723 16795
intro 16796
dne 16797
intro 16798
gen 16799
gen 16800
gen 16801
mp 172 16729 16802
intro 16803
* 230 117
+ 16805 1
= 16806 151
imp 16807 89
all 16808
imp 16809 89
+ 1469 1
= 16811 16805
imp 16812 89
all 16813
imp 16814 89
+ 2033 3622
+ 16805 16816
= 16817 151
spec 16813 16816 1723
+ 10373 64
+ 1469 16820
= 16821 2067
= 1 5933
refl 831
law 16824
subst 16823 831 132 1723 16825
subst 9077 132 831 16826 9079
* 5933 5
+ 10373 16828
+ 1469 16829
* 5933 1
= 16830 16831
= 1 3139
subst 16833 118 17 1723 3212
subst 3646 17 118 16834 3648
= 16830 1
+ 2033 1428
+ 9577 16837
+ 64 16838
* 831 118
* 5933 3139
= 1 16841
= 16841 1
+ 5 230
* 16844 2044
+ 17 475
* 16846 3408
= 16847 1
+ 64 2033
+ 9577 1428
+ 16849 16850
+ 2140 10373
+ 9595 2108
+ 16852 16853
= 16854 1
+ 2033 16850
+ 64 16856
+ 10373 16853
+ 2140 16858
= 16859 10390
+ 10373 9622
+ 9595 11708
= 16861 16862
spec 12716 9577 12717
spec 16863 1428 16864
refl 16857
law 16866
subst 16860 16856 16838 16865 16867
+ 16852 1
+ 2140 11708
= 16869 16870
spec 10500 2033 10501
spec 16871 16850 16872
subst 16855 16857 16839 16868 16873
* 5 2044
* 230 2044
+ 16875 16876
* 17 3408
* 475 3408
+ 16878 16879
= 16880 1
+ 16849 16876
+ 16852 16879
= 16883 16869
= 16879 1
+ 3630 16805
+ 3875 1469
= 16887 1
+ 9577 16805
+ 9595 1469
= 16890 9622
spec 10210 117 10211
refl 16889
law 16893
subst 16891 16805 1428 16892 16894
+ 1 1469
= 16887 16896
refl 16886
law 16898
subst 16897 3630 9577 10212 16899
subst 16888 16889 16850 16895 16900
spec 3975 1 3976
spec 4060 117 16902
subst 16885 16886 16850 16901 16903
refl 16882
law 16905
subst 16884 16876 16850 16904 16906
+ 1 16879
= 16880 16908
= 16878 1
+ 59 2033
+ 69 10373
= 16912 12553
refl 16911
law 16914
subst 16913 59 64 11768 16915
spec 9762 1 9763
spec 72 117 16917
subst 16910 16911 16849 16916 16918
refl 16877
law 16920
subst 16909 16875 16849 16919 16921
subst 16881 16882 16851 16907 16922
* 16846 1
+ 70 3641
= 16924 16925
* 140 1
+ 676 59
= 16927 16928
all 16929
spec 80 5 1723
spec 16930 230 16931
spec 16926 2044 16932
subst 16848 16877 16851 16923 16933
subst 16848 16851 16839 16874 16934
* 16844 118
* 16846 3139
= 16937 16924
refl 16936
law 16939
subst 16938 118 2044 3386 16940
* 1 3139
= 16841 16942
spec 9855 5 9856
refl 16840
law 16945
subst 16943 831 16844 16944 16946
subst 16843 16936 16845 16941 16947
subst 16843 16845 16839 16935 16948
subst 16842 16840 16839 16949 16946
+ 9577 2033
+ 64 16951
+ 1428 16952
+ 9595 10373
+ 2140 16954
+ 2108 16955
= 16956 1
+ 1428 16951
+ 64 16958
+ 2108 16954
+ 2140 16960
= 16961 10390
= 16960 1
+ 1428 2033
+ 9577 16964
+ 2108 10373
+ 9595 16966
= 16967 9622
+ 2108 1
+ 1 2108
= 16969 16970
spec 15 1428 1723
spec 16971 2033 16972
refl 16965
law 16974
subst 16968 16964 16837 16973 16975
+ 2108 9622
+ 9595 16969
= 16977 16978
+ 1417 8
+ 1417 1
+ 5 16981
= 16980 16982
all 16983
spec 34 1428 1723
spec 16984 9577 16985
spec 16979 2033 16986
subst 16963 16965 16838 16976 16987
refl 16959
law 16989
subst 16962 16958 16838 16988 16990
+ 2108 10390
+ 2140 16969
= 16992 16993
spec 16984 64 16985
spec 16994 16951 16995
subst 16957 16959 16839 16991 16996
* 831 1
+ 2033 16998
+ 1428 16999
+ 2108 16829
= 17001 16969
= 16829 1
+ 64 9577
+ 2033 17004
+ 2140 9595
+ 10373 17006
= 17007 1
+ 2033 9577
+ 64 17009
+ 10373 9595
+ 2140 17011
= 17012 10390
spec 12554 9577 12555
refl 17010
law 17015
subst 17013 17009 16951 17014 17016
+ 10373 10390
= 17018 16870
spec 12716 64 12717
spec 17019 9577 17020
subst 17008 17010 16952 17017 17021
= 16829 11708
= 16828 1
* 16844 1
* 16846 5
= 17026 1
+ 59 3630
+ 69 3875
= 17029 1
+ 64 3630
+ 2140 3875
= 17032 10390
refl 17031
law 17034
subst 17033 3630 9577 10212 17035
= 17029 3942
refl 17028
law 17038
subst 17037 59 64 11768 17039
subst 17030 17031 17004 17036 17040
spec 16926 1 16932
subst 17027 17028 17004 17041 17042
= 16828 64
refl 16998
law 17045
subst 17044 831 16844 16944 17046
subst 17024 17025 17004 17043 17047
refl 16999
law 17049
subst 17023 16998 17004 17048 17050
subst 17003 17005 16952 17022 17051
refl 17000
law 17053
subst 17002 16999 16952 17052 17054
+ 1 16829
= 16830 17056
+ 16805 16999
refl 17058
law 17059
subst 17057 16805 1428 16892 17060
subst 16836 17000 16953 17055 17061
subst 16836 16953 16839 16997 17062
subst 16836 16839 16840 16950 17063
subst 16832 118 17 16835 17064
subst 16822 831 132 16827 17065
mp 16818 16819 17066
intro 17067
mp 16815 1723 17068
intro 17069
gen 17070
mp 121 1723 17071
intro 17072
dne 17073
mp 16810 1723 17074
intro 17075
gen 17076
mp 136 1723 17077
intro 17078
dne 17079
intro 17080
intro 17081
gen 17082
gen 17083
gen 17084
gen 17085
mp 163 16804 17086
intro 17087
+ 1384 1
= 17089 138
imp 17090 89
all 17091
imp 17092 89
+ 1161 1
= 17094 1384
imp 17095 89
all 17096
imp 17097 89
+ 1384 8
= 17099 138
spec 17096 8 1723
+ 1161 18
= 17102 2044
= 17102 5934
= 17102 1
+ 5 3112
+ 1 17106
+ 831 118
+ 5933 3139
= 1 17109
= 17109 1
+ 16844 2044
+ 16846 3408
= 17113 1
+ 1 3112
+ 5 17115
spec 32 3112 10005
+ 230 2044
+ 5 17118
+ 475 3408
+ 17 17120
= 17121 25
= 17120 1
+ 1 1384
+ 5 1161
= 17125 8
spec 9855 117 9856
refl 17124
law 17128
subst 17126 1384 3112 17127 17129
+ 366 8
+ 5 3882
= 17131 17132
all 17133
spec 34 230 1723
spec 17134 1 17135
spec 3080 117 17136
subst 17123 17124 17115 17130 17137
refl 17119
law 17139
subst 17122 17118 17115 17138 17140
+ 16846 1
+ 17 3078
= 17142 17143
spec 9652 230 9653
spec 17144 2044 17145
subst 17114 17119 17116 17141 17146
subst 17114 17116 17107 17117 17147
+ 16844 118
+ 16846 3139
= 17150 17142
refl 17149
law 17152
subst 17151 118 2044 3386 17153
+ 1 3139
= 17109 17155
refl 17108
law 17157
subst 17156 831 16844 16944 17158
subst 17111 17149 17112 17154 17159
subst 17111 17112 17107 17148 17160
subst 17110 17108 17107 17161 17158
+ 3112 13
+ 132 475
+ 17164 9703
= 17165 1
+ 1 16844
+ 117 17167
+ 5 16846
+ 132 17169
= 17170 1
+ 117 16844
+ 1 17172
+ 132 16846
+ 5 17174
= 17175 8
+ 132 25
= 17177 16759
spec 3396 5 3397
spec 17178 230 17179
refl 17173
law 17181
subst 17176 17172 17106 17180 17182
spec 3122 16844 10148
subst 17171 17173 17107 17183 17184
+ 230 13
+ 117 17186
+ 475 9703
+ 132 17188
= 17189 133
= 17188 1
+ 1 831
+ 5 5933
= 17193 8
refl 17192
law 17195
subst 17194 831 16844 16944 17196
spec 3080 5 17136
subst 17191 17192 17167 17197 17198
refl 17187
law 17200
subst 17190 17186 17167 17199 17201
+ 17164 1
+ 132 3078
= 17203 17204
= 3675 3393
all 17206
spec 23 117 1723
spec 17207 230 17208
spec 17205 13 17209
subst 17166 17187 17168 17202 17210
subst 17166 17168 17107 17185 17211
+ 3112 8
+ 17164 18
= 17214 17203
refl 17213
law 17216
subst 17215 8 13 9947 17217
+ 1 18
= 17102 17219
refl 17099
law 17221
subst 17220 1384 3112 17127 17222
subst 17105 17213 17163 17218 17223
subst 17105 17163 17107 17212 17224
subst 17105 17107 17108 17162 17225
subst 17104 118 17 16835 17226
subst 17103 831 132 16827 17227
mp 17100 17101 17228
intro 17229
mp 17098 1723 17230
intro 17231
gen 17232
mp 121 1723 17233
intro 17234
dne 17235
mp 17093 1723 17236
intro 17237
gen 17238
mp 136 1723 17239
intro 17240
dne 17241
intro 17242
intro 17243
gen 17244
gen 17245
gen 17246
gen 17247
mp 150 17088 17248
intro 17249
= 3120 17
spec 14087 8 1723
+ 230 18
= 17253 1
= 17253 13
= 1 5283
subst 17256 3139 117 1723 8012
refl 117
law 17258
subst 11508 117 3139 17257 17259
+ 1 3408
+ 5283 5
= 1 17262
= 17262 1
+ 8179 5
= 17265 1
+ 5 3383
spec 32 132 10005
+ 17 831
= 17269 25
spec 3068 1 3069
refl 3121
law 17272
subst 17270 133 3383 17271 17273
+ 8179 1
+ 17 3066
= 17275 17276
spec 9652 132 9653
spec 17277 1 17278
subst 17266 3121 17267 17274 17279
subst 17266 17267 17261 17268 17280
= 17262 13
spec 3068 5 3069
refl 3140
law 17284
subst 17282 3139 3408 17283 17285
subst 17264 3425 17261 17281 17286
subst 17263 3140 17261 17287 17285
+ 132 13
+ 230 9703
= 17290 1
+ 5 5283
= 17292 8
refl 17155
law 17294
subst 17293 3139 3408 17283 17295
spec 3081 1 3082
spec 3395 5 17297
subst 17291 17155 17261 17296 17298
= 17253 3066
refl 3120
law 17301
subst 17300 8 13 9947 17302
subst 17254 17289 17261 17299 17303
subst 17254 17261 3140 17288 17304
subst 17255 3139 117 17260 17305
subst 17254 118 17 16835 17306
mp 17251 17252 17307
intro 17308
mp 14089 1723 17309
intro 17310
gen 17311
mp 121 1723 17312
intro 17313
dne 17314
mp 4541 1723 17315
intro 17316
gen 17317
mp 121 1723 17318
intro 17319
dne 17320
intro 17321
intro 17322
gen 17323
gen 17324
gen 17325
mp 131 17250 17326
intro 17327
= 2078 1
spec 111 0 1723
= 2620 1
subst 17331 5 1 1723 2630
mp 17329 17330 17332
intro 17333
intro 17334
gen 17335
gen 17336
mp 116 17328 17337
intro 17338
= 2070 198
spec 105 51 1723
subst 1126 198 346 2092 6029
subst 2075 346 198 17342 2072
mp 17340 17341 17343
intro 17344
gen 17345
mp 108 17339 17346
intro 17347
spec 100 1 1723
spec 3 1 1723
mp 3 17349 17350
intro 17351
gen 17352
mp 103 17348 17353
intro 17354
= 2076 1
spec 95 0 1723
mp 17356 17357 2082
intro 17358
gen 17359
mp 98 17355 17360
intro 17361
* 1 0
= 17363 0
spec 90 0 1723
mul0 1
law 17366
mp 17364 17365 17367
intro 17368
gen 17369
mp 93 17362 17370
intro 17371
* 69 198
* 5 198
* 17 17374
= 17373 17375
imp 84 17376
all 17377
* 59 0
* 5 17363
= 17379 17380
ind 84
* 69 0
= 17383 1
* 5 0
* 17 0
= 17386 70
= 1 17385
refl 17363
law 17389
subst 17388 17363 0 17367 17390
refl 17385
law 17392
subst 17387 0 17363 17391 17393
= 1 17386
mul0 5
law 17396
subst 17395 17385 0 17397 17393
subst 2529 17385 17380 17394 17398
mul0 59
law 17400
subst 17384 0 17380 17399 17401
mp 17381 17382 17402
* 732 6
= 17404 1
+ 82 69
* 732 5
+ 17407 732
= 17408 1
+ 83 69
+ 12964 732
= 17411 1
+ 59 5
* 17 17413
+ 69 17
* 117 17415
= 17416 676
* 17 6
= 1 17418
mulS 5 1
law 17420
refl 17374
law 17422
subst 17419 17374 17413 17421 17423
refl 17414
law 17425
subst 17417 17413 17374 17424 17426
= 1 17416
+ 69 1
* 117 17429
+ 12964 676
= 17430 17431
spec 10564 59 10565
spec 17432 5 17433
subst 17428 17414 17410 17434 17426
subst 17412 17414 17375 17427 17435
= 17408 12072
refl 17406
law 17438
subst 17437 82 83 1723 17439
subst 17409 17410 17375 17436 17440
mulS 69 1
law 17442
subst 17405 17406 17375 17441 17443
intro 17444
gen 17445
mp 17378 17403 17446
gen 17447
gen 17448
mp 87 17372 17449
intro 17450
* 1190 5
= 17452 1
* 1 18
* 5 1190
= 17455 1
+ 2030 64
+ 2033 2140
= 17458 1
+ 70 64
+ 153 2140
+ 153 1
= 17461 17462
spec 66 1 1723
spec 65 5 17464
refl 17460
law 17466
subst 17463 64 59 17465 17467
= 17458 2155
spec 65 17 17464
refl 17457
law 17471
subst 17469 2030 70 17470 17472
subst 17459 17460 77 17468 17473
* 5 118
+ 2033 59
= 17475 17476
spec 73 17 9799
spec 17477 5 17478
subst 17456 17457 77 17474 17479
* 1190 1
* 1 1190
= 17481 17482
spec 66 18 1723
spec 17483 1 17484
subst 17453 17454 77 17480 17485
gen 17486
gen 17487
gen 17488
mp 81 17451 17489
intro 17490
* 17 16598
* 17 198
+ 69 17493
= 17492 17494
imp 72 17495
all 17496
* 5 2076
+ 59 17385
= 17498 17499
ind 72
* 17 2078
= 17502 1
= 69 1
+ 59 0
+ 69 0
= 17506 17429
refl 17505
law 17508
subst 17507 0 17385 17398 17509
= 1 17506
add0 59
law 17512
subst 17511 17505 59 17513 17509
subst 17504 17505 17499 17510 17514
= 17502 70
refl 17498
law 17517
subst 17516 2076 1 2082 17518
subst 17503 59 17499 17515 17519
mp 17500 17501 17520
* 117 16612
= 17522 1
* 17 9
s 18
* 117 17525
= 17526 1
+ 68 17
* 117 18
+ 17529 117
= 17530 1
+ 71 17
+ 732 153
+ 17533 117
= 17534 1
+ 70 17
+ 69 17536
+ 153 117
+ 732 17538
+ 732 1
= 17539 17540
* 117 6
= 1 17542
mulS 17 1
law 17544
refl 17493
law 17546
subst 17543 17493 17536 17545 17547
refl 17537
law 17549
subst 17541 17536 17493 17548 17550
+ 17533 1
+ 732 17462
= 17552 17553
+ 4489 5
+ 17555 1
+ 4489 8
= 17556 17557
all 17558
spec 23 69 1723
spec 17559 70 17560
spec 17554 17 17561
subst 17535 17537 17494 17551 17562
= 17530 2044
refl 17528
law 17565
subst 17564 68 71 1723 17566
subst 17531 17532 17494 17563 17567
mulS 17 8
law 17569
subst 17527 17528 17494 17568 17570
= 17522 676
addS 5 1
law 17573
refl 17492
law 17575
subst 17572 16598 9 17574 17576
subst 17523 17524 17494 17571 17577
intro 17578
gen 17579
mp 17497 17521 17580
gen 17581
gen 17582
mp 75 17491 17583
intro 17584
= 17374 2139
imp 65 17586
all 17587
= 17363 48
ind 65
= 17385 1
subst 17591 0 48 1995 17367
mp 17589 17590 17592
= 17418 1
= 17415 1
spec 62 1 1723
spec 61 5 17596
subst 2145 2139 2143 17597 2166
= 17415 42
refl 17413
law 17600
subst 17599 59 64 1723 17601
subst 17595 2143 2139 17598 17602
subst 17594 17413 2139 17603 17421
intro 17604
gen 17605
mp 17588 17593 17606
gen 17607
mp 67 17585 17608
intro 17609
* 6 198
+ 17374 198
= 17611 17612
imp 61 17613
all 17614
+ 17363 0
= 15421 17616
ind 61
= 15425 1
+ 17385 0
= 1 17620
add0 17363
law 17622
refl 17616
law 17624
subst 17621 17616 17363 17623 17625
subst 2529 17363 17616 17626 17391
subst 17619 0 17616 17627 15429
mp 17617 17618 17628
* 173 6
= 17630 1
+ 12518 173
= 17632 1
+ 60 6
+ 69 5
+ 17635 173
= 17636 1
+ 60 5
s 17638
+ 17635 17
s 17640
= 17641 1
+ 17413 1
s 17643
+ 17415 5
s 17645
= 17646 1
+ 17413 198
+ 17415 6
= 17649 16600
refl 17648
law 17651
subst 17650 17413 17374 17424 17652
= 1 17649
addS 17413 1
law 17655
subst 17654 17648 17644 17656 17652
subst 17647 17648 17612 17653 17657
= 17641 198
+ 17635 1
+ 17429 5
= 17660 17661
+ 814 1
+ 17540 5
= 17663 17664
all 17665
spec 29 59 1723
spec 17666 1 17667
spec 17662 5 17668
refl 17639
law 17670
subst 17659 17638 17643 17669 17671
subst 17642 17644 17612 17658 17672
addS 60 5
law 17674
subst 17637 17639 17612 17673 17675
= 17632 16604
subst 17677 58 60 1723 15549
subst 17633 17634 17612 17676 17678
mulS 6 1
law 17680
subst 17631 15547 17612 17679 17681
intro 17682
gen 17683
mp 17615 17629 17684
gen 17685
mp 63 17610 17686
intro 17687
* 51 198
= 17689 198
imp 56 17690
all 17691
= 14324 0
ind 56
mp 17693 17694 14404
* 51 6
= 17696 1
+ 55 51
+ 347 51
= 17699 1
+ 55 0
s 17701
+ 347 0
s 17703
= 17704 1
s 55
= 348 198
refl 17706
law 17708
subst 17707 55 1 1723 17709
= 17704 198
add0 55
law 17712
refl 17702
law 17714
subst 17711 17701 55 17713 17715
subst 17705 17706 198 17710 17716
addS 55 0
law 17718
subst 17700 17702 198 17717 17719
mulS 51 1
law 17721
subst 17697 17698 198 17720 17722
intro 17723
gen 17724
mp 17692 17695 17725
mp 57 17688 17726
intro 17727
= 9745 1
+ 17363 1
+ 17385 5
= 17731 1
= 17731 13
refl 17730
law 17734
subst 17733 17363 0 17367 17735
subst 17732 2 1 17350 17736
mulS 1 0
law 17738
subst 17729 17730 1 17737 17739
gen 17740
mp 54 17728 17741
intro 17742
* 0 198
= 17744 0
imp 49 17745
all 17746
* 0 0
= 17748 0
ind 49
mul0 0
law 17751
mp 17749 17750 17752
* 0 6
= 17754 1
+ 48 0
+ 1970 0
= 17757 1
add0 48
law 17759
subst 17758 48 0 1723 17760
mulS 0 1
law 17762
subst 17755 17756 0 17761 17763
intro 17764
gen 17765
mp 17747 17753 17766
mp 50 17743 17767
intro 17768
= 118 25
imp 17770 14579
= 133 8
= 132 5
imp 17772 17773
all 17774
spec 40 17 1723
spec 17775 5 17776
spec 17771 1 17777
= 140 1
= 16656 1
spec 14 5 2071
subst 17780 13 8 17781 1723
subst 17779 42 8 17782 16692
mp 36 17778 17783
intro 17784
gen 17785
gen 17786
gen 17787
mp 47 17769 17788
intro 17789
+ 17 198
= 17791 16598
imp 17792 37
imp 38 17793
all 17794
= 2078 2076
imp 17796 109
ind 38
subst 17331 2076 1 2082 1723
subst 5529 2078 1 17799 2633
intro 17800
mp 17797 17798 17801
= 16651 9
inj 25 8
law 17804
+ 117 6
= 17806 1
subst 17807 16598 9 17574 1723
= 1 17806
addS 17 1
law 17810
refl 17791
law 17812
subst 17809 17791 16651 17811 17813
subst 16654 17791 9 17808 17814
mp 17803 17805 17815
mp 36 1723 17816
intro 17817
intro 17818
gen 17819
mp 17795 17802 17820
gen 17821
gen 17822
mp 41 17790 17823
intro 17824
+ 117 18
= 17826 1
+ 1190 5
= 17828 1
+ 9703 1
+ 3729 1
= 17831 10417
spec 9652 17 9653
spec 17832 1 17833
= 17828 13
spec 2045 5 2046
refl 19
law 17837
subst 17835 18 9703 17836 17838
subst 17829 17830 31 17834 17839
= 1 17828
+ 1190 1
= 17842 10416
spec 3142 5 3143
spec 17843 1 17844
subst 17841 19 20 17845 17838
subst 17827 19 31 17840 17846
gen 17847
gen 17848
gen 17849
mp 35 17825 17850
intro 17851
+ 17 13
+ 140 17
= 1 17854
spec 3142 1 3143
spec 9651 5 17856
refl 26
law 17858
subst 17855 26 17853 17857 17859
= 17826 118
refl 20
law 17862
subst 17861 8 13 9947 17863
subst 17827 17853 26 17860 17864
subst 17829 20 26 17865 17845
gen 17866
gen 17867
gen 17868
mp 30 17852 17869
intro 17870
+ 18 198
+ 17 16598
= 17872 17873
imp 21 17874
all 17875
+ 8 0
+ 5 2076
= 17877 17878
ind 21
+ 18 0
= 17881 1
= 18 25
refl 2076
law 17884
subst 5638 2076 1 2082 17885
refl 8
law 17887
subst 17883 1 2076 17886 17888
add0 8
law 17890
subst 17882 8 17878 17889 17891
mp 17879 17880 17892
+ 1190 6
= 17894 1
s 19
s 17828
= 17897 1
s 20
s 17826
= 17900 1
+ 17 9
+ 117 17525
= 17903 118
= 1 16612
subst 17905 16598 9 17574 16624
refl 17902
law 17907
subst 17904 9 16598 17906 17908
= 1 17903
addS 17 8
law 17911
subst 17910 17902 17899 17912 17908
subst 17901 17902 17873 17909 17913
= 17897 198
refl 17896
law 17916
subst 17915 19 20 1723 17917
subst 17898 17899 17873 17914 17918
addS 18 1
law 17920
subst 17895 17896 17873 17919 17921
intro 17922
gen 17923
mp 17876 17893 17924
gen 17925
gen 17926
mp 24 17871 17927
intro 17928
= 16598 12262
imp 14 17930
all 17931
= 2076 2
ind 14
= 1 3665
refl 2
law 17936
subst 17935 2 1 17350 17937
subst 17329 1 2 17938 2082
mp 17933 17934 17939
= 17525 1
s 13
= 1 12265
spec 11 1 1723
spec 10 5 17944
subst 17943 12262 17942 17945 12310
= 17525 198
refl 9
law 17948
subst 17947 8 13 1723 17949
subst 17941 17942 12262 17946 17950
subst 16613 9 12262 17951 17574
intro 17952
gen 17953
mp 17932 17940 17954
gen 17955
mp 16 17929 17956
intro 17957
+ 6 198
s 16598
= 17959 17960
imp 10 17961
all 17962
+ 198 0
= 17964 2077
ind 10
+ 6 0
= 17967 1
subst 16553 1 2076 17886 6029
add0 198
law 17970
subst 17968 198 2077 17969 17971
mp 17965 17966 17972
+ 173 6
= 17974 1
s 7
s 12268
= 17977 1
s 9
s 17525
= 17980 198
refl 17979
law 17982
subst 17981 9 16598 17906 17983
= 17977 198
refl 17976
law 17986
subst 17985 7 9 1723 17987
subst 17978 17979 17960 17984 17988
addS 6 1
law 17990
subst 17975 17976 17960 17989 17991
intro 17992
gen 17993
mp 17963 17973 17994
gen 17995
mp 12 17958 17996
intro 17997
+ 0 198
= 17999 198
imp 3 18000
all 18001
= 14421 0
ind 3
mp 18003 18004 14423
+ 0 6
= 18006 1
s 2
s 3665
= 18009 198
refl 18008
law 18011
subst 18010 2 1 1723 18012
addS 0 1
law 18014
subst 18007 18008 198 18013 18015
intro 18016
gen 18017
mp 18002 18005 18018
mp 4 17998 18019"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n0 * n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (n0 * n1)) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = (n0 * n2)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n0 * n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (n0 * n1))) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 * n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 * n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n3 + n4) = (n0 * n2))))))))) :=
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
