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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
* 1 10
s 11
= 3 12
imp 13 6
all 14
imp 15 6
* 2 12
+ 17 0
= 4 18
imp 19 6
all 20
imp 21 6
imp 22 6
imp 16 23
imp 24 6
s 4
+ 26 2
v n6
= 27 28
imp 29 6
all 30
imp 31 6
s 10
+ 33 2
v n3
* 26 35
s 36
= 34 37
imp 38 6
all 39
imp 40 6
v n4
* 2 37
+ 43 10
= 42 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 41 49
imp 50 6
* 10 2
v n7
= 52 53
imp 54 6
all 55
imp 56 6
= 52 35
imp 58 6
all 59
imp 60 6
= 2 1
imp 61 62
imp 57 63
all 64
s 33
+ 66 2
s 26
* 68 35
s 69
= 67 70
imp 71 6
all 72
imp 73 6
* 2 70
+ 75 33
= 42 76
imp 77 6
all 78
imp 79 6
imp 80 6
imp 74 81
imp 82 6
imp 65 83
imp 65 6
= 34 70
imp 86 6
all 87
imp 88 6
+ 75 10
= 42 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 89 95
imp 96 6
imp 85 97
imp 98 6
imp 84 99
imp 100 6
imp 51 101
imp 32 102
all 103
all 104
s 35
+ 106 2
s 42
* 108 10
s 109
= 107 110
imp 111 6
all 112
imp 113 6
* 2 110
+ 115 35
= 4 116
imp 117 6
all 118
imp 119 6
imp 120 6
imp 114 121
imp 122 6
imp 123 6
imp 105 124
imp 125 6
imp 126 6
imp 25 127
imp 128 6
imp 129 6
all 130
imp 131 6
imp 132 6
all 133
imp 134 6
= 3 10
imp 136 6
all 137
imp 138 6
imp 135 139
imp 9 140
all 141
all 142"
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
= 59 485
imp 641 89
all 642
imp 643 89
imp 644 386
all 645
imp 646 406
imp 646 89
imp 648 420
imp 649 89
imp 647 650
imp 651 89
imp 307 652
imp 375 653
all 654
all 655
imp 371 89
imp 656 657
imp 658 89
imp 659 89
imp 371 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 89
all 666
imp 667 89
all 668
= 356 17
imp 670 89
all 671
imp 672 89
= 356 5
imp 674 89
all 675
imp 676 89
= 356 69
imp 678 89
all 679
imp 680 89
imp 677 681
imp 673 682
all 683
all 684
* 127 1
= 686 17
imp 687 89
all 688
imp 689 89
= 686 69
imp 691 89
all 692
imp 693 89
imp 690 694
all 695
all 696
all 697
imp 188 123
all 699
all 700
= 25 69
imp 702 89
all 703
imp 704 89
imp 677 705
all 706
all 707
= 8 127
imp 709 89
all 710
imp 711 89
= 59 17
imp 713 89
all 714
imp 715 89
imp 712 716
imp 677 717
all 718
imp 136 89
imp 719 720
imp 721 89
imp 722 89
imp 677 723
imp 724 89
imp 725 89
all 726
imp 727 89
all 728
all 729
imp 677 212
all 731
* 5 5
* 5 733
s 734
= 58 735
imp 736 89
all 737
imp 738 89
imp 677 739
all 740
* 127 17
* 742 59
* 163 70
= 743 744
all 745
all 746
all 747
all 748
= 356 142
imp 750 89
all 751
imp 752 89
= 8 142
imp 754 89
all 755
imp 756 89
imp 757 587
imp 677 758
all 759
= 25 127
imp 761 89
all 762
imp 763 89
* 183 240
s 765
* 766 5
* 261 240
s 768
* 769 1
s 770
= 767 771
imp 772 89
all 773
imp 774 89
imp 775 89
all 776
imp 777 89
imp 234 778
imp 764 779
imp 760 780
imp 753 781
all 782
all 783
all 784
all 785
s 70
* 5 787
+ 788 1
* 17 789
s 790
s 69
* 792 787
= 791 793
all 794
all 795
all 796
imp 219 384
imp 677 798
all 799
= 7 127
imp 801 89
all 802
imp 803 89
* 6 142
s 805
* 806 1
* 323 17
s 808
= 807 809
imp 810 89
all 811
imp 812 89
imp 804 813
all 814
imp 815 89
all 816
imp 817 89
imp 800 818
imp 673 819
all 820
all 821
s 266
+ 742 5
* 823 824
+ 17 825
* 1 824
+ 827 17
* 828 261
+ 829 5
= 826 830
all 831
all 832
all 833
all 834
* 323 1
= 836 5
imp 837 89
all 838
imp 839 89
+ 240 5
= 841 329
imp 842 89
all 843
imp 844 89
imp 845 89
imp 327 846
imp 847 89
imp 840 848
imp 336 849
all 850
all 851
all 852
all 853
all 854
= 356 127
imp 856 89
all 857
imp 858 89
imp 712 591
imp 677 860
all 861
= 5 329
imp 863 89
all 864
imp 865 89
imp 866 89
imp 327 867
imp 868 89
= 184 240
imp 870 89
all 871
imp 872 89
* 183 485
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 376 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
= 127 881
imp 889 89
all 890
imp 891 89
imp 892 89
imp 879 893
imp 894 89
imp 888 895
imp 873 896
all 897
all 898
imp 899 89
imp 869 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 712 905
imp 862 906
imp 859 907
all 908
all 909
all 910
all 911
imp 307 757
all 913
all 914
all 915
all 916
= 143 5
imp 918 89
all 919
imp 920 89
* 183 142
s 922
= 7 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 5
= 127 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 888 936
imp 873 937
all 938
all 939
imp 940 89
all 941
imp 942 89
imp 921 943
imp 719 944
imp 677 945
all 946
all 947
all 948
all 949
s 246
= 429 951
imp 952 89
all 953
imp 954 89
* 1 951
+ 956 127
= 17 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 955 962
imp 963 89
= 184 485
imp 965 89
all 966
imp 967 89
* 183 376
s 969
= 7 970
imp 971 89
all 972
imp 973 89
* 1 970
+ 975 5
= 491 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
imp 983 307
imp 968 984
all 985
all 986
imp 987 89
imp 964 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
all 996
all 997
all 998
all 999
* 183 491
s 1001
= 7 1002
imp 1003 89
all 1004
imp 1005 89
* 1 1002
+ 1007 5
= 540 1008
imp 1009 89
all 1010
imp 1011 89
imp 1012 89
imp 1006 1013
imp 1014 89
imp 1015 888
imp 873 1016
all 1017
all 1018
= 184 127
imp 1020 89
all 1021
imp 1022 89
= 240 929
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
imp 927 1028
imp 1029 89
imp 1030 888
imp 1023 1031
imp 1019 1032
all 1033
all 1034
all 1035
all 1036
all 1037
all 1038
all 1039
imp 968 504
all 1041
all 1042
imp 964 89
imp 1043 1044
imp 1045 89
imp 1046 89
imp 371 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 591 386
all 1056
imp 1057 89
imp 1058 535
imp 1055 1059
all 1060
all 1061
all 1062
s 261
+ 1064 1
= 1065 510
imp 1066 89
all 1067
imp 1068 89
+ 515 261
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 507 1078
imp 1079 89
imp 1080 89
imp 371 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1057 1089
imp 1055 1090
all 1091
all 1092
all 1093
imp 1055 89
all 1095
imp 1096 89
all 1097
all 1098
s 376
= 184 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 553
all 1105
all 1106
s 241
* 1108 5
s 1109
= 429 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 127
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1107 1124
imp 1125 89
imp 1126 89
imp 371 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
= 1 6
imp 594 1136
= 1 5
imp 596 1138
imp 1139 89
imp 1137 1140
imp 1141 89
imp 1135 1142
imp 634 1143
all 1144
all 1145
all 1146
all 1147
+ 491 485
= 184 1149
imp 1150 89
all 1151
imp 1152 89
v n10
= 59 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 386
all 1159
imp 1160 406
imp 1160 89
imp 1162 420
imp 1163 89
imp 1161 1164
imp 1165 89
imp 307 1166
imp 1153 1167
all 1168
all 1169
+ 485 142
s 1171
* 1172 5
s 1173
= 429 1174
imp 1175 89
all 1176
imp 1177 89
* 1 1174
+ 1179 127
= 17 1180
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
imp 1178 1185
imp 1186 89
imp 1187 89
imp 1170 1188
imp 1189 89
imp 1190 89
imp 371 1191
imp 1192 89
imp 1193 89
all 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
+ 127 17
= 8 1200
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
imp 136 1205
imp 1206 89
imp 1199 1207
all 1208
all 1209
imp 1055 1210
all 1211
all 1212
all 1213
= 184 491
imp 1215 89
all 1216
imp 1217 89
imp 1218 1167
all 1219
all 1220
* 486 5
s 1222
= 239 1223
imp 1224 89
all 1225
imp 1226 89
* 1 1223
+ 1228 142
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1227 1234
imp 1235 89
imp 1236 89
imp 1221 1237
imp 1238 89
imp 1239 89
imp 371 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 539 1167
all 1249
all 1250
imp 1251 572
imp 1252 89
imp 1253 89
imp 371 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1262 123
imp 1248 1263
imp 147 1264
all 1265
all 1266
all 1267
all 1268
all 1269
= 70 5
imp 1271 89
all 1272
imp 1273 89
imp 207 123
imp 1274 1275
all 1276
all 1277
= 48 5
imp 1279 89
all 1280
imp 1281 89
imp 1282 206
all 1283
imp 716 119
imp 1274 1285
all 1286
all 1287
= 59 51
imp 1289 89
all 1290
imp 1291 89
imp 1292 385
all 1293
imp 716 1293
all 1295
imp 89 89
imp 1296 1297
imp 1297 1296
imp 1299 89
imp 1298 1300
imp 1301 89
all 1302
imp 716 385
imp 1292 1304
all 1305
imp 1306 1297
imp 1297 1306
imp 1308 89
imp 1307 1309
imp 1310 89
all 1311
= 184 51
imp 1313 89
all 1314
imp 1315 89
imp 1292 386
all 1317
imp 1318 406
imp 1318 89
imp 1320 420
imp 1321 89
imp 1319 1322
imp 1323 89
imp 307 1324
imp 1316 1325
all 1326
all 1327
s 51
* 1329 5
s 1330
= 429 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 127
= 17 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 89
imp 1328 1345
imp 1346 89
imp 1347 89
imp 371 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
all 1354
imp 1355 89
imp 1356 385
all 1357
= 5 51
imp 1359 89
hyp
+ 1329 1
= 1362 17
imp 1363 89
all 1364
imp 1365 89
imp 968 425
all 1367
all 1368
imp 1369 1044
imp 1370 89
imp 1371 89
imp 371 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
= 184 1329
imp 1381 89
all 1382
imp 1383 89
imp 1384 425
all 1385
all 1386
s 1329
* 1388 5
s 1389
= 1362 1390
imp 1391 89
all 1392
imp 1393 89
* 1 1390
+ 1395 51
= 17 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1394 1401
imp 1402 89
imp 1403 89
imp 1387 1404
imp 1405 89
imp 1406 89
imp 371 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
= 1362 127
imp 1416 89
all 1417
imp 1418 89
imp 1384 504
all 1420
all 1421
imp 1422 1404
imp 1423 89
imp 1424 89
imp 371 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 539 504
all 1434
all 1435
imp 1436 572
imp 1437 89
imp 1438 89
imp 371 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 677
imp 1433 1448
imp 1419 1449
= 1362 142
imp 1451 89
all 1452
imp 1453 89
imp 1384 553
all 1455
all 1456
= 239 1390
imp 1458 89
all 1459
imp 1460 89
+ 1395 142
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 89
imp 1457 1470
imp 1471 89
imp 1472 89
imp 371 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1218 553
all 1482
all 1483
= 429 1223
imp 1485 89
all 1486
imp 1487 89
+ 1228 127
= 17 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1488 1494
imp 1495 89
imp 1496 89
imp 1484 1497
imp 1498 89
imp 1499 89
imp 371 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 123
imp 1481 1509
imp 1454 1510
all 1511
imp 1384 1167
all 1513
all 1514
imp 1515 1470
imp 1516 89
imp 1517 89
imp 371 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 1263
imp 1419 1527
all 1528
all 1529
v n11
= 59 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 386
all 1536
imp 1537 406
imp 1537 89
imp 1539 420
imp 1540 89
imp 1538 1541
imp 1542 89
imp 307 1543
imp 1218 1544
all 1545
all 1546
imp 1547 1237
imp 1548 89
imp 1549 89
imp 371 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 539 1544
all 1559
all 1560
imp 1561 572
imp 1562 89
imp 1563 89
imp 371 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 123
imp 1558 1573
imp 147 1574
all 1575
all 1576
all 1577
spec 1269 5 1361
spec 1578 1329 1579
spec 1530 5 1580
spec 1512 51 1581
spec 1450 1 1582
mp 1366 1583 1361
imp 384 1293
all 1585
imp 1316 425
all 1587
all 1588
= 356 1331
imp 1590 89
all 1591
imp 1592 89
+ 1336 0
= 17 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
imp 1593 1599
imp 1600 89
imp 1601 89
imp 1589 1602
imp 1603 89
imp 1604 89
imp 371 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1316 504
all 1614
all 1615
imp 1616 1345
imp 1617 89
imp 1618 89
imp 371 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 591 1293
all 1628
= 1065 1390
imp 1630 89
all 1631
imp 1632 89
+ 1395 261
= 17 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 1641 89
imp 1422 1642
imp 1643 89
imp 1644 89
imp 371 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1629 1653
imp 1627 1654
imp 968 553
all 1656
all 1657
imp 1658 1044
imp 1659 89
imp 1660 89
imp 371 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 587 386
all 1670
imp 490 553
all 1672
all 1673
imp 1674 1078
imp 1675 89
imp 1676 89
imp 371 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1671 1685
imp 1669 1686
all 1687
spec 1093 5 1361
spec 1688 51 1689
spec 1655 0 1690
imp 102 385
imp 384 1692
all 1693
imp 1694 89
imp 428 657
imp 1696 89
imp 1697 89
imp 371 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 375 504
all 1707
all 1708
imp 1709 442
imp 1710 89
imp 1711 89
imp 371 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 591 1692
all 1721
imp 1722 89
imp 1723 1627
imp 1720 1724
imp 1671 89
imp 1674 524
imp 1727 89
imp 1728 89
imp 371 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1726 1737
imp 1669 1738
all 1739
spec 1062 5 1361
spec 1740 0 1741
spec 1725 0 1742
spec 668 5 1361
mp 1706 1743 1744
= 51 5
= 1362 5
imp 1747 89
all 1748
imp 1749 89
= 51 1
imp 1751 89
imp 1750 1752
spec 204 51 1361
spec 1753 5 1754
mp 1366 1755 1361
= 1 17
refl 5
law 1758
subst 1757 5 51 1361 1759
mp 1746 1756 1760
intro 1761
= 70 0
imp 1763 89
all 1764
imp 1765 89
= 70 17
imp 1767 89
all 1768
imp 1769 89
spec 1693 5 1361
spec 92 5 1361
mp 1770 1771 1772
spec 102 5 1361
mp 1766 1773 1774
mp 1359 1762 1775
intro 1776
mp 1695 1745 1777
mp 1613 1691 1778
imp 1586 1297
imp 1297 1586
imp 1781 89
imp 1780 1782
spec 1302 5 1361
mp 1781 1361 1361
intro 1785
intro 1786
mp 1783 1784 1787
intro 1788
dne 1789
intro 1361
mp 1297 1790 1791
mp 1586 1779 1792
mp 1415 1584 1793
mp 1380 1794 1361
intro 1795
imp 1746 89
imp 1752 1750
imp 677 1798
spec 225 51 1361
spec 1799 5 1800
mp 673 1801 1361
refl 51
law 1803
subst 385 51 5 1361 1804
mp 1359 1361 1805
intro 1806
mp 1797 1802 1807
mp 1366 1796 1808
mp 677 1361 1809
intro 1810
imp 1751 677
spec 125 51 1361
spec 1812 1 1813
spec 1357 1 1361
imp 873 653
all 1816
all 1817
* 261 5
s 1819
= 239 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 142
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
imp 1833 89
imp 1818 1834
imp 1835 89
imp 1836 89
imp 371 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
subst 1845 5 51 1361 1361
mp 1356 1815 1846
refl 1
law 1848
subst 1138 1 51 1847 1849
mp 1751 1814 1850
mp 677 1361 1851
intro 1852
mp 1360 1811 1853
intro 1854
dne 1855
intro 1856
intro 1857
gen 1858
gen 1859
intro 1860
= 1362 1331
imp 1862 89
all 1863
imp 1864 89
+ 1336 51
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1865 1871
imp 1872 89
imp 1873 89
imp 1328 1874
imp 1875 89
imp 1876 89
imp 371 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 239 1331
imp 1886 89
all 1887
imp 1888 89
+ 1336 142
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1889 1895
imp 1896 89
imp 1897 89
imp 1328 1898
imp 1899 89
imp 1900 89
imp 371 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1356 119
imp 1909 1910
all 1911
imp 539 1325
all 1913
all 1914
imp 1915 623
imp 1916 89
imp 1917 89
imp 371 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1915 572
imp 1927 89
imp 1928 89
imp 371 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 119
imp 1926 1938
all 1939
all 1940
spec 639 51 1361
spec 1941 51 1942
spec 1912 1 1943
spec 1911 51 1944
mp 1356 1945 1361
imp 1292 1692
all 1947
imp 375 1325
all 1949
all 1950
imp 1951 657
imp 1952 89
imp 1953 89
imp 371 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1951 442
imp 1963 89
imp 1964 89
imp 371 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
= 1065 1331
imp 1974 89
all 1975
imp 1976 89
+ 1336 261
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1328 1986
imp 1987 89
imp 1988 89
imp 371 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1948 1997
imp 1973 1998
imp 968 1325
all 2000
all 2001
imp 2002 1044
imp 2003 89
imp 2004 89
imp 371 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 490 1325
all 2014
all 2015
imp 2016 1078
imp 2017 89
imp 2018 89
imp 371 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1318 2027
imp 2013 2028
all 2029
spec 1093 51 1361
spec 2030 0 2031
spec 1999 0 2032
spec 668 51 1361
mp 1962 2033 2034
imp 1948 1297
imp 1297 1948
imp 2037 89
imp 2036 2038
spec 1311 0 1361
mp 2037 1361 1361
intro 2041
intro 2042
mp 2039 2040 2043
intro 2044
dne 2045
mp 1297 2046 1791
mp 1948 2035 2047
mp 1885 1946 2048
intro 2049
gen 2050
mp 1358 1861 2051
intro 2052
intro 1791
mp 1307 1361 2054
spec 1293 1 1361
mp 1292 2056 1361
intro 2057
intro 2058
gen 2059
intro 2060
mp 1308 2055 2061
intro 2062
gen 2063
mp 1312 2053 2064
intro 2065
mp 1298 1361 2054
mp 1299 2067 2061
intro 2068
gen 2069
mp 1303 2066 2070
intro 2071
spec 1287 1 1361
spec 1286 51 2073
mp 1292 2074 1361
spec 97 1 1361
mp 97 2075 2076
intro 2077
gen 2078
mp 1294 2072 2079
intro 2080
= 5 0
imp 2082 89
= 17 1
imp 712 2084
imp 136 2085
spec 229 5 1361
spec 2086 1 2087
= 686 5
imp 2089 89
all 2090
imp 2091 89
imp 207 136
imp 2092 2093
spec 1277 5 1361
spec 2094 1 2095
mp 1274 2096 1361
mp 207 2097 1361
mp 123 2088 2098
spec 1277 1 1361
spec 1276 5 2100
mp 716 2101 1361
mp 2083 2102 1361
mp 219 2099 2103
mp 119 1361 2104
intro 2105
subst 1757 5 0 1361 1759
subst 119 0 5 2107 1361
intro 2108
= 48 17
imp 2110 89
all 2111
imp 2112 89
spec 1283 5 1361
subst 384 1 0 1361 1361
mp 2113 2114 2115
mp 2082 2109 2116
subst 1138 1 5 2117 1849
mp 119 1361 2118
intro 2119
mp 207 2106 2120
intro 2121
dne 2122
mp 119 1361 2123
intro 2124
subst 1138 1 0 1361 1849
subst 2084 0 1 2126 1361
intro 2127
spec 1283 1 1361
subst 716 5 0 1361 1361
mp 1282 2129 2130
mp 206 2128 2131
mp 119 1361 2132
intro 2133
mp 2083 2125 2134
intro 2135
dne 2136
intro 2137
intro 2138
gen 2139
gen 2140
mp 1288 2081 2141
intro 2142
spec 49 1 1361
* 0 5
= 1 2145
refl 48
law 2147
subst 2146 48 5 1361 2148
subst 2084 48 0 2144 2149
mp 2082 1361 2150
intro 2151
gen 2152
mp 1281 1361 2153
intro 2154
dne 2155
intro 2156
gen 2157
mp 1284 2143 2158
intro 2159
+ 163 1
= 2161 17
imp 2162 89
all 2163
imp 2164 89
= 128 163
imp 2166 89
all 2167
imp 2168 89
= 143 161
imp 2170 89
all 2171
imp 2172 89
= 162 5
imp 2174 89
all 2175
imp 2176 89
imp 2177 921
imp 2173 2178
+ 240 1
= 2180 17
imp 2181 89
all 2182
imp 2183 89
= 2180 5
imp 2185 89
all 2186
imp 2187 89
imp 123 2188
imp 2184 2189
all 2190
spec 140 17 1361
spec 2191 70 2192
spec 2179 5 2193
* 142 5
= 143 2195
imp 2196 89
all 2197
imp 2198 89
imp 677 2199
spec 707 17 1361
spec 2200 1 2201
= 0 1
imp 2203 89
imp 2204 677
imp 112 2205
spec 225 0 1361
spec 2206 1 2207
spec 112 1 1361
mp 112 2208 2209
refl 0
law 2211
subst 206 0 1 1361 2212
mp 206 1361 2213
intro 2214
mp 2204 2210 2215
mp 677 2202 2216
mp 2169 2194 2217
= 163 1
imp 2219 2177
spec 125 70 1361
spec 2220 5 2221
mp 1271 2222 1361
mp 2165 2218 2223
intro 2224
* 17 0
mul0 17
law 2227
= 163 686
refl 70
law 2230
subst 2229 1 0 1361 2231
subst 2219 2226 0 2228 2232
= 1 163
subst 2234 70 5 1361 2231
subst 2084 70 0 2233 2235
mp 2082 1361 2236
intro 2237
mp 207 2225 2238
mp 132 1361 2239
intro 2240
gen 2241
mp 1273 1361 2242
intro 2243
dne 2244
intro 2245
intro 2246
gen 2247
gen 2248
mp 1278 2160 2249
intro 2250
= 25 150
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 132 2256
+ 540 240
= 184 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 1544
all 2263
all 2264
+ 376 127
s 2266
* 2267 5
s 2268
= 239 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 142
= 17 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
imp 2282 89
imp 2265 2283
imp 2284 89
imp 2285 89
imp 371 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
+ 1154 485
= 184 2295
imp 2296 89
all 2297
imp 2298 89
v n12
= 59 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 386
all 2305
imp 2306 406
imp 2306 89
imp 2308 420
imp 2309 89
imp 2307 2310
imp 2311 89
imp 307 2312
imp 2299 2313
all 2314
all 2315
+ 491 142
s 2317
* 2318 5
s 2319
= 429 2320
imp 2321 89
all 2322
imp 2323 89
* 1 2320
+ 2325 127
= 17 2326
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
imp 2324 2331
imp 2332 89
imp 2333 89
imp 2316 2334
imp 2335 89
imp 2336 89
imp 371 2337
imp 2338 89
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
= 8 148
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 921 2350
imp 2351 89
imp 2345 2352
+ 1531 485
= 184 2354
imp 2355 89
all 2356
imp 2357 89
v n13
= 59 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 386
all 2364
imp 2365 406
imp 2365 89
imp 2367 420
imp 2368 89
imp 2366 2369
imp 2370 89
imp 307 2371
imp 2358 2372
all 2373
all 2374
+ 540 142
s 2376
* 2377 5
s 2378
= 429 2379
imp 2380 89
all 2381
imp 2382 89
* 1 2379
+ 2384 127
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2383 2390
imp 2391 89
imp 2392 89
imp 2375 2393
imp 2394 89
imp 2395 89
imp 371 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
+ 240 17
= 8 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
imp 2188 2410
imp 2411 89
imp 2404 2412
all 2413
= 184 540
imp 2415 89
all 2416
imp 2417 89
imp 2418 1544
all 2419
all 2420
+ 241 1
* 1100 5
s 2423
= 2422 2424
imp 2425 89
all 2426
imp 2427 89
* 1 2424
+ 2429 240
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2428 2435
imp 2436 89
imp 2437 89
imp 2421 2438
imp 2439 89
imp 2440 89
imp 371 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
= 184 1154
imp 2450 89
all 2451
imp 2452 89
imp 2453 2313
all 2454
all 2455
s 491
* 2457 5
s 2458
= 429 2459
imp 2460 89
all 2461
imp 2462 89
* 1 2459
+ 2464 127
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2463 2470
imp 2471 89
imp 2472 89
imp 2456 2473
imp 2474 89
imp 2475 89
imp 371 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
+ 2300 485
= 184 2485
imp 2486 89
all 2487
imp 2488 89
v n14
= 59 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 386
all 2495
imp 2496 406
imp 2496 89
imp 2498 420
imp 2499 89
imp 2497 2500
imp 2501 89
imp 307 2502
imp 2489 2503
all 2504
all 2505
+ 1154 142
s 2507
* 2508 5
s 2509
= 429 2510
imp 2511 89
all 2512
imp 2513 89
* 1 2510
+ 2515 127
= 17 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 2523 89
imp 2506 2524
imp 2525 89
imp 2526 89
imp 371 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 1207
all 2536
all 2537
imp 2484 2538
imp 968 2372
all 2540
all 2541
imp 2542 1044
imp 2543 89
imp 2544 89
imp 371 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
v n15
= 59 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 386
all 2559
imp 2560 406
imp 2560 89
imp 2562 420
imp 2563 89
imp 2561 2564
imp 2565 89
imp 307 2566
imp 1153 2567
all 2568
all 2569
imp 2570 1188
imp 2571 89
imp 2572 89
imp 371 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 1207
all 2582
all 2583
imp 2553 2584
all 2585
spec 1213 240 1361
spec 2586 142 2587
spec 2539 17 2588
mp 2449 2589 1361
spec 2414 1 2590
spec 2353 5 2591
imp 873 2313
all 2593
all 2594
= 2422 1820
imp 2596 89
all 2597
imp 2598 89
+ 1825 240
= 17 2600
imp 2601 89
all 2602
imp 2603 89
imp 2604 89
imp 2599 2605
imp 2606 89
imp 2607 89
imp 2595 2608
imp 2609 89
imp 2610 89
imp 371 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
= 1 841
refl 143
law 2621
subst 2620 143 127 1361 2622
subst 2619 127 143 2623 1361
mp 2294 2592 2624
mp 132 1361 1361
intro 2626
intro 2627
mp 2257 2625 2628
intro 2629
dne 2630
mp 132 1361 2631
intro 2632
gen 2633
mp 146 1361 2634
intro 2635
dne 2636
intro 2637
intro 2638
intro 2639
gen 2640
gen 2641
gen 2642
gen 2643
gen 2644
mp 1270 2251 2645
intro 2646
+ 491 486
= 184 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 1167
all 2653
all 2654
+ 485 238
s 2656
* 2657 5
s 2658
= 429 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 127
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2655 2673
imp 2674 89
imp 2675 89
imp 371 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
+ 127 183
= 8 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 136 2690
imp 2691 89
imp 2684 2692
all 2693
imp 1209 2694
all 2695
+ 376 0
= 184 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 553
all 2702
all 2703
+ 240 0
s 2705
* 2706 5
s 2707
= 429 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 127
= 17 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
imp 2721 89
imp 2704 2722
imp 2723 89
imp 2724 89
imp 371 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
+ 17 0
= 8 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 123 2739
imp 2740 89
imp 2733 2741
all 2742
ind 1209
imp 2084 136
spec 125 5 1361
spec 2745 1 2746
= 2422 1223
imp 2748 89
all 2749
imp 2750 89
+ 1228 240
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2751 2757
imp 2758 89
imp 2759 89
imp 1221 2760
imp 2761 89
imp 2762 89
imp 371 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 1221 1497
imp 2772 89
imp 2773 89
imp 371 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 2084
imp 2771 2783
= 239 2424
imp 2785 89
all 2786
imp 2787 89
+ 2429 142
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2788 2794
imp 2795 89
imp 2796 89
imp 2421 2797
imp 2798 89
imp 2799 89
imp 371 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
= 429 2424
imp 2809 89
all 2810
imp 2811 89
+ 2429 127
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
imp 2820 89
imp 2421 2821
imp 2822 89
imp 2823 89
imp 371 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 119
imp 2808 2833
all 2834
imp 539 2313
all 2836
all 2837
imp 2838 623
imp 2839 89
imp 2840 89
imp 371 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2838 572
imp 2850 89
imp 2851 89
imp 371 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
all 2858
imp 2859 89
imp 2860 119
imp 2849 2861
all 2862
all 2863
spec 639 127 1361
spec 2864 17 2865
spec 2835 5 2866
spec 2784 1 2867
mp 634 2868 1361
imp 873 1167
all 2870
all 2871
imp 2872 1834
imp 2873 89
imp 2874 89
imp 371 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
add0 17
law 2884
subst 2883 2734 17 2885 1361
mp 583 2869 2886
mp 119 2747 2887
mp 123 1361 2888
+ 5 0
= 1 2890
spec 125 1 1361
spec 124 2890 2892
= 1 2734
add0 5
law 2895
refl 2890
law 2897
subst 2894 2890 5 2896 2898
subst 1757 5 1 2887 1759
subst 119 5 2890 2899 2900
mp 2891 2893 2901
mp 2738 2889 2902
intro 2903
intro 2904
gen 2905
mp 2743 2744 2906
+ 540 376
= 184 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 1544
all 2913
all 2914
+ 376 240
s 2916
* 2917 5
s 2918
= 429 2919
imp 2920 89
all 2921
imp 2922 89
* 1 2919
+ 2924 127
= 17 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
imp 2923 2930
imp 2931 89
imp 2932 89
imp 2915 2933
imp 2934 89
imp 2935 89
imp 371 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 968 2313
all 2947
all 2948
imp 2949 1044
imp 2950 89
imp 2951 89
imp 371 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
spec 1098 142 1361
spec 2963 150 2964
= 143 17
imp 2966 89
all 2967
imp 2968 89
+ 142 261
= 25 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
+ 142 127
= 8 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 921 2983
imp 2984 89
= 59 1171
imp 2986 89
all 2987
imp 2988 89
imp 2989 385
imp 380 2990
all 2991
imp 2992 89
+ 240 238
= 8 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2188 2999
imp 3000 89
imp 2992 209
imp 2993 119
imp 3003 89
imp 3002 3004
s 2908
= 184 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 1544
all 3011
all 3012
s 2917
* 3014 5
s 3015
= 239 3016
imp 3017 89
all 3018
imp 3019 89
* 1 3016
+ 3021 142
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3020 3027
imp 3028 89
imp 3029 89
imp 3013 3030
imp 3031 89
imp 3032 89
imp 371 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
+ 1154 491
= 184 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 2313
all 3047
all 3048
s 1149
* 3050 5
s 3051
= 239 3052
imp 3053 89
all 3054
imp 3055 89
* 1 3052
+ 3057 142
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3056 3063
imp 3064 89
imp 3065 89
imp 3049 3066
imp 3067 89
imp 3068 89
imp 371 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
s 3042
= 184 3078
imp 3079 89
all 3080
imp 3081 89
imp 3082 2313
all 3083
all 3084
s 3050
* 3086 5
s 3087
= 429 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 127
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
imp 3101 89
imp 3085 3102
imp 3103 89
imp 3104 89
imp 371 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
= 59 2916
imp 3114 89
all 3115
imp 3116 89
imp 3117 385
imp 495 3118
all 3119
imp 3120 1136
imp 3120 89
imp 3122 1138
imp 3123 89
imp 3121 3124
imp 3125 89
imp 3113 3126
imp 3077 3127
+ 1531 540
= 184 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 2372
all 3134
all 3135
* 3006 5
s 3137
= 239 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 142
= 17 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
imp 3151 89
imp 3136 3152
imp 3153 89
imp 3154 89
imp 371 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
s 3129
= 184 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 2372
all 3169
all 3170
s 3006
* 3172 5
s 3173
= 429 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 127
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
imp 3187 89
imp 3171 3188
imp 3189 89
imp 3190 89
imp 371 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
= 59 1149
imp 3200 89
all 3201
imp 3202 89
imp 3203 385
imp 544 3204
all 3205
imp 3206 1136
imp 3206 89
imp 3208 1138
imp 3209 89
imp 3207 3210
imp 3211 89
imp 3199 3212
imp 3163 3213
all 3214
imp 539 2503
all 3216
all 3217
imp 3218 623
imp 3219 89
imp 3220 89
imp 371 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 1104 2503
all 3230
all 3231
imp 3232 1124
imp 3233 89
imp 3234 89
imp 371 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 1158 592
all 3244
imp 3245 1136
imp 3245 89
imp 3247 1138
imp 3248 89
imp 3246 3249
imp 3250 89
imp 3243 3251
imp 3229 3252
all 3253
all 3254
spec 1147 240 1361
spec 3255 148 3256
spec 3215 1 3257
spec 3128 5 3258
mp 2944 3259 1361
+ 142 183
s 148
+ 240 261
= 3263 1
+ 17 142
+ 51 3265
+ 240 127
s 3267
= 1 3268
= 3268 1
+ 3265 51
+ 127 240
+ 3272 51
= 3273 1
+ 51 142
+ 17 3275
+ 127 356
+ 51 128
= 3277 3278
+ 142 8
+ 5 143
= 3280 3281
all 3282
spec 34 17 1361
spec 3283 51 3284
spec 3279 142 3285
+ 142 51
+ 17 3287
+ 240 51
+ 127 3289
= 3290 128
+ 1 240
= 2180 3292
spec 15 142 1361
spec 3293 51 3294
refl 3288
law 3296
subst 3291 3287 3275 3295 3297
+ 3272 1
+ 127 2180
= 3299 3300
+ 142 5
+ 3302 1
= 3303 3280
all 3304
spec 23 17 1361
spec 3305 142 3306
spec 3301 51 3307
subst 3274 3288 3276 3298 3308
subst 3274 3276 3266 3286 3309
s 3265
= 1 3273
+ 3265 0
s 3313
+ 3272 0
s 3315
= 3316 208
add0 3265
law 3318
refl 3314
law 3320
subst 3317 3313 3265 3319 3321
addS 3265 0
law 3323
subst 3274 3314 3311 3322 3324
refl 3271
law 3326
subst 3312 3271 3311 3325 3327
= 3268 208
spec 3293 17 3294
refl 3262
law 3331
subst 3329 148 3265 3330 3332
subst 3270 3311 3271 3328 3333
subst 3270 3271 3266 3310 3334
subst 3269 3262 3266 3335 3332
+ 51 17
+ 142 3337
+ 51 127
+ 240 3339
= 3340 1
+ 51 148
+ 51 3267
= 3343 356
refl 3342
law 3345
subst 3344 148 3265 3330 3346
+ 240 356
+ 51 2180
= 3348 3349
+ 485 8
+ 485 1
+ 5 3352
= 3351 3353
all 3354
spec 34 142 1361
spec 3355 51 3356
spec 3350 17 3357
subst 3341 3342 3266 3347 3358
= 3263 2180
= 261 1
+ 17 51
+ 1 127
= 128 3363
spec 15 17 1361
spec 3364 51 3365
+ 127 51
= 1 3367
= 3367 1
s 2734
+ 127 0
s 3371
= 3372 208
refl 3370
law 3374
subst 3373 2734 17 2885 3375
addS 17 0
law 3377
subst 3369 3370 183 3376 3378
refl 3362
law 3380
subst 3368 3362 183 3379 3381
subst 3361 3362 3337 3366 3382
refl 3261
law 3384
subst 3360 183 3337 3383 3385
subst 3264 3338 3266 3359 3386
subst 3264 3266 3262 3336 3387
subst 2619 3261 3262 3388 1361
mp 3041 3260 3389
mp 3003 1361 1361
intro 3391
intro 3392
mp 3005 3390 3393
intro 3394
dne 3395
mp 2993 3396 1361
subst 1757 5 1 3397 1759
= 8 2970
imp 3399 89
all 3400
imp 3401 89
mp 921 1361 1361
+ 2978 1
= 3404 2970
imp 3405 89
all 3406
imp 3407 89
+ 240 142
= 25 3409
imp 3410 89
all 3411
imp 3412 89
+ 3409 1
= 3414 5
imp 3415 89
all 3416
imp 3417 89
imp 3418 123
imp 3413 3419
spec 140 1 1361
spec 139 1200 3421
spec 3420 2685 3422
mp 2982 3423 1361
= 128 261
imp 3425 89
all 3426
imp 3427 89
= 143 142
imp 3429 89
all 3430
imp 3431 89
= 2180 240
imp 3433 89
all 3434
imp 3435 89
= 3414 841
imp 3437 89
all 3438
imp 3439 89
imp 921 3440
imp 3436 3441
= 3352 485
imp 3443 89
all 3444
imp 3445 89
+ 485 17
+ 3447 1
+ 485 5
= 3448 3449
imp 3450 89
all 3451
imp 3452 89
imp 123 3453
imp 3446 3454
all 3455
+ 376 1
= 3457 127
imp 3458 89
all 3459
imp 3460 89
+ 376 17
+ 3462 1
= 3463 150
imp 3464 89
all 3465
imp 3466 89
imp 123 3467
imp 3461 3468
all 3469
all 3470
spec 159 127 1361
spec 3471 127 3472
spec 3456 17 3473
spec 3442 183 3474
spec 107 127 1361
mp 3432 3475 3476
spec 117 17 1361
mp 3428 3477 3478
mp 3408 3424 3479
mp 3402 3403 3480
intro 3481
subst 3001 1 5 3398 3482
mp 2977 1361 3483
intro 3484
mp 3002 1361 1361
intro 3486
intro 3487
mp 3005 3390 3488
intro 3489
dne 3490
mp 2992 3491 1361
subst 1757 5 208 3492 1759
= 7 2970
imp 3494 89
all 3495
imp 3496 89
= 143 6
imp 3498 89
all 3499
imp 3500 89
= 3352 17
imp 3502 89
all 3503
imp 3504 89
= 3352 5
imp 3506 89
all 3507
imp 3508 89
imp 123 3509
imp 3505 3510
all 3511
spec 140 127 1361
spec 3512 1 3513
spec 2190 208 3514
mp 921 3515 1361
spec 117 1 1361
mp 117 3516 3517
mp 3501 1361 3518
= 7 6
imp 3520 89
all 3521
imp 3522 89
= 184 183
imp 3524 89
all 3525
imp 3526 89
imp 201 201
imp 3527 3528
= 429 17
imp 3530 89
all 3531
imp 3532 89
= 429 5
imp 3534 89
all 3535
imp 3536 89
imp 123 3537
imp 3533 3538
all 3539
spec 140 208 1361
spec 3540 208 3541
spec 3529 2685 3542
= 208 208
= 6 1
imp 3545 201
spec 125 208 1361
spec 3546 208 3547
refl 208
law 3549
mp 3544 3548 3550
mp 3523 3543 3551
s 2978
+ 3553 1
= 3554 2970
imp 3555 89
all 3556
imp 3557 89
= 7 3553
imp 3559 89
all 3560
imp 3561 89
s 3409
= 184 3563
imp 3564 89
all 3565
imp 3566 89
+ 3563 1
= 3568 5
imp 3569 89
all 3570
imp 3571 89
imp 3572 201
imp 3567 3573
s 1200
spec 3540 3575 3541
spec 3574 2685 3576
spec 190 1 1361
spec 189 1200 3578
mp 2982 3579 1361
mp 3562 3577 3580
= 3575 2685
= 3553 1
imp 3583 3572
spec 125 3575 1361
spec 3584 2685 3585
+ 17 127
+ 51 3587
= 1 2970
= 2970 1
+ 127 3337
+ 142 3339
= 3592 1
+ 51 1200
+ 51 2978
= 3595 356
+ 1 142
= 143 3597
spec 15 127 1361
spec 3598 17 3599
refl 3594
law 3601
subst 3596 1200 3587 3600 3602
+ 142 356
+ 51 143
= 3604 3605
+ 240 8
+ 5 2180
= 3607 3608
all 3609
spec 34 127 1361
spec 3610 51 3611
spec 3606 17 3612
subst 3593 3594 3588 3603 3613
= 2970 143
refl 2685
law 3616
subst 3615 183 3337 3383 3617
subst 3590 3591 3588 3614 3618
subst 3589 2685 3588 3619 3617
+ 3587 51
+ 127 142
+ 3622 51
= 3623 1
+ 17 3339
spec 3279 127 3285
+ 17 3367
+ 127 3287
= 3628 128
spec 3598 51 3599
refl 3627
law 3631
subst 3629 3367 3339 3630 3632
+ 3622 1
+ 127 143
= 3634 3635
spec 3305 127 3306
spec 3636 51 3637
subst 3624 3627 3625 3633 3638
subst 3624 3625 3588 3626 3639
s 3587
= 1 3623
+ 3587 0
s 3643
+ 3622 0
s 3645
= 3646 208
add0 3587
law 3648
refl 3644
law 3650
subst 3647 3643 3587 3649 3651
addS 3587 0
law 3653
subst 3624 3644 3641 3652 3654
refl 3621
law 3656
subst 3642 3621 3641 3655 3657
= 3553 208
refl 3575
law 3660
subst 3659 1200 3587 3600 3661
subst 3583 3641 3621 3658 3662
subst 3583 3621 3588 3640 3663
subst 3583 3588 2685 3620 3664
mp 3582 3586 3665
mp 3558 3581 3666
mp 3497 3552 3667
mp 3497 3519 3668
intro 3669
subst 3001 208 5 3493 3670
mp 2977 1361 3671
intro 3672
mp 2993 3485 3673
intro 3674
dne 3675
intro 3676
mp 2982 1361 1361
intro 3678
intro 3679
mp 2984 1361 3680
intro 3681
dne 3682
mp 2982 3677 3683
intro 3684
intro 3403
intro 3686
mp 2984 1361 3687
intro 3688
dne 3689
mp 921 3685 3690
intro 3691
= 429 3052
imp 3693 89
all 3694
imp 3695 89
+ 3057 127
= 17 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 3696 3702
imp 3703 89
imp 3704 89
imp 3049 3705
imp 3706 89
imp 3707 89
imp 371 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
= 8 3409
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 2188 3721
imp 3722 89
imp 3716 3723
spec 3724 1 1361
mp 2944 3725 1361
mp 2985 3692 3726
mp 2977 1361 3727
intro 3728
gen 3729
mp 2946 2965 3730
intro 3731
dne 3732
intro 3733
gen 3734
intro 3735
gen 3736
mp 2696 2907 3737
intro 3738
gen 3739
gen 3740
gen 3741
mp 1214 2647 3742
intro 3743
+ 508 1
= 3745 1110
imp 3746 89
all 3747
imp 3748 89
+ 1115 238
= 17 3750
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
imp 3749 3755
imp 3756 89
imp 3757 89
imp 1107 3758
imp 3759 89
imp 3760 89
imp 371 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
= 184 2457
imp 3770 89
all 3771
imp 3772 89
imp 3773 1167
all 3774
all 3775
s 486
* 3777 5
s 3778
= 239 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 142
= 17 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
imp 3792 89
imp 3776 3793
imp 3794 89
imp 3795 89
imp 371 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
= 429 3779
imp 3805 89
all 3806
imp 3807 89
+ 3784 127
= 17 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3808 3814
imp 3815 89
imp 3816 89
imp 3776 3817
imp 3818 89
imp 3819 89
imp 371 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 119
imp 3804 3829
s 540
= 184 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 1544
all 3836
all 3837
s 1100
* 3839 5
s 3840
= 239 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 142
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3854 89
imp 3838 3855
imp 3856 89
imp 3857 89
imp 371 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
= 429 3841
imp 3867 89
all 3868
imp 3869 89
+ 3846 127
= 17 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3870 3876
imp 3877 89
imp 3878 89
imp 3838 3879
imp 3880 89
imp 3881 89
imp 371 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 119
imp 3866 3891
all 3892
spec 2864 183 2865
spec 3893 1 3894
spec 3830 6 3895
mp 1135 3896 1361
imp 587 385
imp 644 3898
all 3899
= 1065 3779
imp 3901 89
all 3902
imp 3903 89
+ 3784 261
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3904 3910
imp 3911 89
imp 3912 89
imp 3776 3913
imp 3914 89
imp 3915 89
imp 371 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3900 3924
imp 2782 3925
imp 968 1544
all 3927
all 3928
imp 3929 1044
imp 3930 89
imp 3931 89
imp 371 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 490 1544
all 3941
all 3942
imp 3943 1078
imp 3944 89
imp 3945 89
imp 371 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 388 3954
imp 3940 3955
all 3956
spec 1093 127 1361
spec 3957 17 3958
spec 3926 5 3959
mp 634 3960 1361
mp 594 3961 1361
mp 3769 3897 3962
intro 3963
mp 1137 1361 3964
= 239 1110
imp 3966 89
all 3967
imp 3968 89
+ 1115 142
= 17 3970
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
imp 3969 3975
imp 3976 89
imp 3977 89
imp 1107 3978
imp 3979 89
imp 3980 89
imp 371 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
spec 3830 5 3895
mp 1135 3990 1361
imp 3900 89
imp 3992 3828
imp 2782 3993
imp 3943 524
imp 3995 89
imp 3996 89
imp 371 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 408 4005
imp 3940 4006
all 4007
spec 1062 127 1361
spec 4008 17 4009
spec 3994 5 4010
mp 634 4011 1361
mp 596 4012 1361
mp 3989 3991 4013
intro 4014
mp 1139 3965 4015
intro 4016
intro 4017
intro 4018
gen 4019
gen 4020
gen 4021
gen 4022
mp 1148 3744 4023
intro 4024
imp 535 89
all 4026
imp 4027 89
imp 1097 4028
all 4029
imp 453 89
all 4031
imp 4032 89
ind 1097
spec 4031 0 1361
spec 668 1 1361
mp 668 4035 4036
intro 4037
mp 4033 4034 4038
imp 1135 89
all 4040
imp 4041 89
spec 4040 1 1361
imp 596 1135
imp 583 4044
imp 968 1167
all 4046
all 4047
imp 4048 1044
imp 4049 89
imp 4050 89
imp 371 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 490 1167
all 4060
all 4061
imp 4062 524
imp 4063 89
imp 4064 89
imp 371 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 648 4073
imp 4059 4074
all 4075
spec 1062 17 1361
spec 4076 5 4077
spec 4045 1 4078
mp 1055 4079 1361
mp 1058 4080 1361
mp 535 4043 4081
intro 4082
mp 4042 1361 4083
intro 4084
spec 4040 208 1361
= 1065 1110
imp 4087 89
all 4088
imp 4089 89
+ 1115 261
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 1107 4099
imp 4100 89
imp 4101 89
imp 371 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 594 4110
imp 583 4111
imp 4062 1078
imp 4113 89
imp 4114 89
imp 371 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 646 4123
imp 4059 4124
all 4125
spec 1093 17 1361
spec 4126 5 4127
spec 4112 1 4128
mp 1055 4129 1361
mp 1057 4130 1361
mp 1089 4086 4131
intro 4132
mp 4042 1361 4133
intro 4134
mp 1058 4085 4135
intro 4136
dne 4137
mp 4042 1361 4138
intro 4139
gen 4140
mp 1096 1361 4141
intro 4142
dne 4143
intro 4144
gen 4145
mp 4030 4039 4146
gen 4147
mp 1099 4025 4148
intro 4149
+ 1108 1
= 4151 3779
imp 4152 89
all 4153
imp 4154 89
+ 3784 241
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
imp 4163 89
imp 3776 4164
imp 4165 89
imp 4166 89
imp 371 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
= 7 766
imp 4176 89
all 4177
imp 4178 89
* 1 766
+ 4180 5
= 485 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4179 4186
imp 4187 89
imp 4188 307
imp 3773 4189
all 4190
all 4191
imp 4192 89
imp 4163 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
all 4199
imp 888 307
imp 3835 4201
all 4202
all 4203
imp 4204 89
imp 3878 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
= 540 976
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 974 4218
imp 4219 89
imp 4220 307
imp 968 4221
all 4222
all 4223
imp 4224 89
imp 964 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
all 4233
all 4234
spec 999 5 1361
spec 4235 1 4236
spec 997 261 4237
spec 4213 183 4238
+ 3777 1
= 4240 3841
imp 4241 89
all 4242
imp 4243 89
+ 3846 486
= 17 4245
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 4244 4250
imp 4251 89
imp 4252 89
imp 3838 4253
imp 4254 89
imp 4255 89
imp 371 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
s 1154
= 184 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 2313
all 4270
all 4271
+ 3839 1
s 2457
* 4274 5
s 4275
= 4273 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 1100
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
imp 4289 89
imp 4272 4290
imp 4291 89
imp 4292 89
imp 371 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 380 385
imp 495 4302
all 4303
imp 4304 4163
imp 4304 89
= 2422 3779
imp 4307 89
all 4308
imp 4309 89
+ 3784 240
= 17 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4310 4316
imp 4317 89
imp 4306 4318
imp 4319 89
imp 4305 4320
imp 4321 89
= 127 364
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 362 4327
imp 4328 89
= 240 300
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 298 4334
imp 4335 89
= 240 399
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 397 4341
imp 4342 89
imp 1537 4343
= 240 413
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 412 4349
imp 4350 89
imp 1539 4351
imp 4352 89
imp 4344 4353
imp 4354 89
imp 4336 4355
imp 3835 4356
all 4357
all 4358
= 127 4245
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4244 4364
imp 4365 89
imp 4366 89
imp 4359 4367
imp 4368 89
imp 4369 89
imp 4329 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
spec 4299 5 1361
spec 4373 1 1361
* 51 127
s 4378
= 356 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 0
= 142 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
= 356 486
imp 4393 89
all 4394
imp 4395 89
= 356 1100
imp 4397 89
all 4398
imp 4399 89
* 51 142
s 4401
= 7 4402
imp 4403 89
all 4404
imp 4405 89
* 1 4402
+ 4407 5
= 240 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4406 4413
imp 4414 89
* 51 17
s 4416
= 7 4417
imp 4418 89
all 4419
imp 4420 89
* 1 4417
+ 4422 5
= 127 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
imp 4415 4430
imp 4400 4431
spec 4191 0 1361
spec 4432 0 4433
spec 460 240 1361
mp 4396 4434 4435
mp 4392 4436 1361
mp 371 1361 4437
= 5 376
imp 4439 89
* 391 240
s 4441
= 390 4442
imp 4443 89
all 4444
imp 4445 89
* 1 4442
+ 4447 6
= 485 4448
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 4446 4453
imp 4454 89
+ 391 1
= 4456 2457
imp 4457 89
all 4458
imp 4459 89
= 1065 3831
imp 4461 89
all 4462
imp 4463 89
* 1064 485
s 4465
= 7 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 5
= 376 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
* 1064 142
s 4480
= 7 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 5
= 240 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
imp 4479 4494
imp 4464 4495
imp 983 4188
imp 4269 4497
all 4498
spec 4499 6 1361
spec 4496 208 4500
= 1065 6
imp 4502 89
all 4503
imp 4504 89
imp 3537 4505
spec 190 6 1361
spec 4506 376 4507
mp 1218 4508 1361
mp 4460 4501 4509
imp 1160 4455
= 7 4442
imp 4512 89
all 4513
imp 4514 89
+ 4447 5
= 485 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 1162 4523
imp 4524 89
imp 4511 4525
= 429 540
imp 4527 89
all 4528
imp 4529 89
* 261 485
s 4531
= 7 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 5
= 376 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
imp 1535 592
all 4546
= 390 4466
imp 4548 89
all 4549
imp 4550 89
+ 4471 6
= 376 4552
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 4551 4557
imp 4558 89
imp 4547 4559
imp 4547 89
imp 4561 4479
imp 4562 89
imp 4560 4563
imp 4564 89
imp 4545 4565
imp 4530 4566
* 391 376
s 4568
= 390 4569
imp 4570 89
all 4571
imp 4572 89
* 1 4569
+ 4574 6
= 491 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4573 4580
imp 4581 89
imp 2306 4582
= 7 4569
imp 4584 89
all 4585
imp 4586 89
+ 4574 5
= 491 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4587 4593
imp 4594 89
imp 2308 4595
imp 4596 89
imp 4583 4597
imp 4598 89
imp 983 4599
imp 2453 4600
all 4601
spec 4602 5 1361
spec 4567 1 4603
mp 1218 4604 1361
all 4499
s 1531
= 184 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 1016
all 4612
all 4613
= 429 3831
imp 4615 89
all 4616
imp 4617 89
imp 348 4545
imp 4618 4619
imp 4614 4620
s 2300
= 184 4622
imp 4623 89
all 4624
imp 4625 89
* 183 540
s 4627
= 7 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 5
= 1154 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 983
imp 4626 4642
all 4643
all 4644
imp 4188 983
imp 4269 4646
imp 4645 4647
all 4648
* 183 1154
s 4650
= 7 4651
imp 4652 89
all 4653
imp 4654 89
* 1 4651
+ 4656 5
= 1531 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4655 4662
imp 4663 89
imp 4664 1015
imp 873 4665
all 4666
all 4667
imp 888 1015
imp 1023 4669
imp 4668 4670
all 4671
all 4672
* 183 1531
s 4674
= 7 4675
imp 4676 89
all 4677
imp 4678 89
* 1 4675
+ 4680 5
= 2300 4681
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 4679 4686
imp 4687 89
= 1154 881
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 879 4693
imp 4694 89
imp 4688 4695
imp 873 4696
all 4697
all 4698
= 491 929
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 927 4704
imp 4705 89
imp 4706 4641
imp 1023 4707
imp 4699 4708
all 4709
all 4710
all 4711
* 183 2300
s 4713
= 7 4714
imp 4715 89
all 4716
imp 4717 89
* 1 4714
+ 4719 5
= 2359 4720
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
imp 4718 4725
imp 4726 89
imp 4727 888
imp 873 4728
all 4729
all 4730
imp 1030 4664
imp 1023 4732
imp 4731 4733
all 4734
all 4735
all 4736
all 4737
= 2490 1008
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 1006 4743
imp 4744 89
imp 4745 888
imp 873 4746
all 4747
all 4748
= 2300 881
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 879 4754
imp 4755 89
imp 1030 4756
imp 1023 4757
imp 4749 4758
all 4759
all 4760
all 4761
all 4762
all 4763
spec 1039 240 1361
spec 4764 142 4765
spec 4738 127 4766
spec 4712 17 4767
spec 4673 1100 4768
spec 4649 5 4769
spec 4621 1 4770
mp 4606 4771 1361
mp 3773 4772 1361
mp 307 4773 1361
mp 4188 4605 4774
mp 4511 1361 1361
intro 4776
intro 4777
mp 4526 4775 4778
intro 4779
dne 4780
mp 1160 4781 1361
mp 4455 4510 4782
intro 4783
mp 1161 1361 4784
spec 4496 1 4500
mp 4460 4786 4509
mp 4524 1361 1361
intro 4788
intro 4789
mp 4526 4775 4790
intro 4791
dne 4792
mp 1162 4793 1361
mp 4523 4787 4794
intro 4795
mp 1163 4785 4796
intro 4797
intro 4798
= 25 491
imp 4800 89
all 4801
imp 4802 89
imp 2084 89
imp 4804 3537
imp 136 4805
spec 225 5 1361
spec 4806 376 4807
= 429 6
imp 4809 89
all 4810
imp 4811 89
imp 4812 136
spec 700 5 1361
spec 4813 376 4814
mp 3773 4815 1361
mp 4803 4808 4816
mp 4440 4817 1361
mp 1218 4799 4818
mp 1166 1361 4819
intro 4820
imp 1535 1304
all 4822
* 389 142
s 4824
= 4456 4825
imp 4826 89
all 4827
imp 4828 89
* 1 4825
+ 4830 183
= 240 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 4829 4836
imp 4837 89
imp 4823 4838
imp 4823 89
= 184 4825
imp 4841 89
all 4842
imp 4843 89
+ 4830 17
= 240 4845
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
imp 4844 4850
imp 4851 89
imp 4840 4852
imp 4853 89
imp 4839 4854
imp 4855 89
subst 1757 5 376 1361 1759
imp 1158 385
imp 1535 4858
all 4859
s 3831
* 4861 142
s 4862
= 390 4863
imp 4864 89
all 4865
imp 4866 89
* 1 4863
+ 4868 6
= 240 4869
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 4867 4874
imp 4875 89
imp 4860 4876
imp 4860 89
= 7 4863
imp 4879 89
all 4880
imp 4881 89
+ 4868 5
= 240 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4882 4888
imp 4889 89
imp 4878 4890
imp 4891 89
imp 4877 4892
imp 4893 89
* 2457 127
s 4895
= 7 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 5
= 142 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
+ 1100 1
= 4910 4896
imp 4911 89
all 4912
imp 4913 89
+ 4901 376
= 142 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4914 4920
imp 4921 89
+ 2457 1
* 3831 142
s 4924
= 4923 4925
imp 4926 89
all 4927
imp 4928 89
* 1 4925
+ 4930 491
= 240 4931
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 4929 4936
imp 4937 89
= 7 4925
imp 4939 89
all 4940
imp 4941 89
+ 4930 5
= 240 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4942 4948
imp 4949 89
= 376 1
imp 4950 4951
imp 4938 4952
* 4265 240
s 4954
= 184 4955
imp 4956 89
all 4957
imp 4958 89
* 1 4955
+ 4960 17
= 485 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
imp 4959 4966
imp 4967 89
= 7 4955
imp 4969 89
all 4970
imp 4971 89
+ 4960 5
= 485 4973
imp 4974 89
all 4975
imp 4976 89
imp 4977 89
imp 4972 4978
imp 4979 89
imp 4980 119
imp 4968 4981
all 4982
= 184 4532
imp 4984 89
all 4985
imp 4986 89
+ 4537 17
= 376 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4987 4993
imp 4994 89
imp 4545 119
imp 4995 4996
all 4997
all 4998
= 491 329
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 327 5004
imp 5005 89
= 491 341
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
imp 340 5011
imp 5012 89
imp 5013 119
imp 5006 5014
all 5015
all 5016
all 5017
spec 354 127 1361
spec 5018 17 5019
spec 4999 376 5020
spec 4983 485 5021
spec 4953 1 5022
* 2457 240
s 5024
= 4910 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 376
= 485 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
= 4923 2457
imp 5039 89
all 5040
imp 5041 89
+ 3831 1
= 5043 3831
imp 5044 89
all 5045
imp 5046 89
* 3831 485
s 5048
= 7 5049
imp 5050 89
all 5051
imp 5052 89
* 1 5049
+ 5054 5
= 376 5055
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
imp 5053 5060
imp 5061 89
imp 5062 4950
imp 5047 5063
spec 4499 376 1361
spec 5064 485 5065
spec 107 1100 1361
mp 5042 5066 5067
mp 5038 5068 1361
mp 4922 5023 5069
= 184 806
imp 5071 89
all 5072
imp 5073 89
* 1 806
+ 5075 17
= 240 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
subst 5083 5 376 1361 1361
mp 4909 5070 5084
subst 4894 485 1 5085 1361
subst 4856 376 5 4857 5086
mp 1166 1361 5087
intro 5088
mp 4440 4821 5089
intro 5090
dne 5091
intro 5092
intro 5093
gen 5094
gen 5095
mp 3776 1361 5096
mp 4163 5097 1361
intro 5098
mp 4166 4438 5099
intro 5100
mp 4169 4377 5101
intro 5102
mp 4375 4376 5103
intro 5104
intro 5105
mp 4305 1361 1791
mp 4304 1361 1361
intro 5108
dne 5109
intro 5110
mp 4319 5107 5111
intro 5112
mp 4322 5106 5113
intro 5114
mp 4192 1361 1361
intro 5116
intro 5117
mp 4194 1361 5118
intro 5119
dne 5120
mp 4192 5115 5121
intro 5122
mp 4163 1361 1361
intro 5124
intro 5125
mp 4194 1361 5126
intro 5127
dne 5128
mp 4163 5123 5129
intro 5130
mp 4195 5131 1361
mp 4301 1361 5132
intro 5133
gen 5134
mp 4197 1361 5135
intro 5136
dne 5137
mp 4264 1361 5138
intro 5139
gen 5140
mp 4200 4239 5141
intro 5142
dne 5143
intro 5144
mp 964 1361 1361
intro 5146
intro 5147
mp 1045 1361 5148
intro 5149
dne 5150
mp 964 5145 5151
intro 5152
mp 1043 1361 1361
intro 5154
intro 5155
mp 1045 1361 5156
intro 5157
dne 5158
mp 1043 5153 5159
intro 5160
mp 1046 1361 1361
intro 5162
intro 5163
mp 1048 1361 5164
intro 5165
dne 5166
mp 1046 5161 5167
intro 5168
mp 371 1361 1361
intro 5170
intro 5171
mp 1048 1361 5172
intro 5173
dne 5174
mp 371 5169 5175
intro 5176
mp 1049 5177 1361
mp 4175 1361 5178
intro 5179
gen 5180
mp 1051 1361 5181
intro 5182
dne 5183
mp 3769 1361 5184
intro 5185
gen 5186
mp 1054 1361 5187
intro 5188
dne 5189
intro 5190
intro 5191
gen 5192
gen 5193
gen 5194
mp 1094 4150 5195
intro 5196
imp 4318 89
imp 3776 5198
imp 5199 89
imp 5200 89
imp 371 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 4318 4193
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
spec 4213 17 4238
+ 486 1
= 5218 3841
imp 5219 89
all 5220
imp 5221 89
+ 3846 485
= 17 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
imp 5222 5228
imp 5229 89
imp 5230 89
imp 3838 5231
imp 5232 89
imp 5233 89
imp 371 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
= 4910 4276
imp 5243 89
all 5244
imp 5245 89
+ 4281 376
= 17 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 5254 89
imp 4272 5255
imp 5256 89
imp 5257 89
imp 371 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
= 127 5223
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5222 5271
imp 5272 89
imp 5273 89
imp 4359 5274
imp 5275 89
imp 5276 89
imp 4329 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
spec 5264 5 1361
spec 5280 1 1361
mp 4318 5097 1361
intro 5285
mp 5200 4438 5286
intro 5287
mp 5203 5284 5288
intro 5289
mp 5282 5283 5290
intro 5291
intro 5292
mp 4305 1361 5111
mp 4319 5294 1791
intro 5295
mp 4322 5293 5296
intro 5297
mp 5210 1361 5118
intro 5299
dne 5300
mp 4192 5298 5301
intro 5302
mp 4318 1361 1361
intro 5304
intro 5305
mp 5210 1361 5306
intro 5307
dne 5308
mp 4318 5303 5309
intro 5310
mp 5211 5311 1361
mp 5266 1361 5312
intro 5313
gen 5314
mp 5213 1361 5315
intro 5316
dne 5317
mp 5242 1361 5318
intro 5319
gen 5320
mp 5216 5217 5321
intro 5322
dne 5323
intro 5324
mp 964 5325 5151
intro 5326
mp 1043 5327 5159
intro 5328
mp 1046 5329 5167
intro 5330
mp 371 5331 5175
intro 5332
mp 1049 5333 1361
mp 5209 1361 5334
intro 5335
gen 5336
mp 1051 1361 5337
intro 5338
dne 5339
mp 3989 1361 5340
intro 5341
gen 5342
mp 1054 1361 5343
intro 5344
dne 5345
intro 5346
intro 5347
gen 5348
gen 5349
gen 5350
mp 1063 5197 5351
intro 5352
* 261 376
s 5354
= 7 5355
imp 5356 89
all 5357
imp 5358 89
* 1 5355
+ 5360 5
= 491 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 5359 5366
imp 5367 89
imp 5368 89
all 5369
imp 1015 89
all 5371
imp 5372 89
= 1154 300
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 298 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
all 5383
spec 483 485 1361
spec 5384 240 5385
spec 5373 5 5386
= 184 5355
imp 5388 89
all 5389
imp 5390 89
+ 5360 17
= 491 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
* 238 491
s 5400
= 7 5401
imp 5402 89
all 5403
imp 5404 89
* 1 5401
+ 5406 5
= 540 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
imp 5405 5412
imp 5413 89
= 184 769
imp 5415 89
all 5416
imp 5417 89
* 1 769
+ 5419 17
= 485 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5418 5425
imp 5426 89
= 7 769
imp 5428 89
all 5429
imp 5430 89
+ 5419 5
= 485 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5431 5437
imp 5438 89
* 238 485
s 5440
= 184 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 17
= 376 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
= 7 5441
imp 5455 89
all 5456
imp 5457 89
+ 5446 5
= 376 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
imp 5466 119
imp 5454 5467
* 241 376
s 5469
= 184 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 17
= 491 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
= 7 5470
imp 5484 89
all 5485
imp 5486 89
+ 5475 5
= 491 5488
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
imp 5487 5493
imp 5494 89
imp 5495 119
imp 5483 5496
all 5497
* 261 491
s 5499
= 184 5500
imp 5501 89
all 5502
imp 5503 89
* 1 5500
+ 5505 17
= 540 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
= 7 5500
imp 5514 89
all 5515
imp 5516 89
+ 5505 5
= 540 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 119
imp 5513 5526
all 5527
all 5528
= 1154 329
imp 5530 89
all 5531
imp 5532 89
imp 5533 89
imp 327 5534
imp 5535 89
= 1154 341
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 340 5541
imp 5542 89
imp 5543 119
imp 5536 5544
all 5545
all 5546
all 5547
spec 354 240 1361
spec 5548 142 5549
spec 5529 17 5550
spec 5498 1 5551
spec 5468 5 5552
= 429 142
imp 5554 89
all 5555
imp 5556 89
= 239 240
imp 5558 89
all 5559
imp 5560 89
imp 5414 5466
imp 5561 5562
imp 968 4642
all 5564
spec 5565 17 1361
spec 5563 1 5566
mp 5557 5567 1361
mp 5368 5568 1361
mp 5439 5553 5569
mp 5427 5570 1361
subst 5414 1 5 5571 1361
mp 5399 1361 5572
intro 5573
gen 5574
mp 5370 5387 5575
intro 5576
dne 5577
intro 5578
intro 5579
intro 5580
gen 5581
gen 5582
gen 5583
gen 5584
gen 5585
gen 5586
gen 5587
mp 1040 5353 5588
intro 5589
imp 757 716
imp 677 5591
all 5592
+ 2405 1
= 5594 5
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
imp 5601 89
imp 677 5602
imp 5603 89
imp 5604 89
all 5605
+ 485 127
+ 5607 1
= 5608 5
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 719 5613
imp 5614 89
imp 5615 89
imp 677 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
spec 729 128 1361
spec 5621 5 5622
imp 1015 307
imp 539 5624
all 5625
all 5626
imp 5627 89
imp 622 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 983 936
imp 968 5637
all 5638
all 5639
imp 5640 89
all 5641
= 8 240
imp 5643 89
all 5644
imp 5645 89
imp 5646 716
imp 677 5647
all 5648
imp 1015 936
imp 539 5650
all 5651
all 5652
imp 5653 89
all 5654
imp 5655 89
imp 3509 5656
imp 5649 5657
imp 677 5658
= 3457 5
imp 5660 89
all 5661
imp 5662 89
imp 4641 936
imp 873 5664
all 5665
all 5666
imp 5667 89
all 5668
imp 5669 89
imp 5663 5670
imp 719 5671
imp 677 5672
all 5673
+ 491 1
= 5675 5
imp 5676 89
all 5677
imp 5678 89
= 1531 881
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 879 5684
imp 5685 89
imp 5686 936
imp 873 5687
all 5688
all 5689
imp 5690 89
all 5691
imp 5692 89
imp 5679 5693
imp 719 5694
imp 677 5695
all 5696
all 5697
spec 949 142 1361
spec 5698 127 5699
spec 5674 17 5700
spec 5659 1 5701
mp 677 5702 1361
mp 5593 5703 1361
= 2180 2405
imp 5705 89
all 5706
imp 5707 89
= 3352 5607
imp 5709 89
all 5710
imp 5711 89
imp 5612 3509
imp 5712 5713
= 3457 17
imp 5715 89
all 5716
imp 5717 89
imp 123 5663
imp 5718 5719
all 5720
spec 140 142 1361
spec 5721 3302 5722
spec 5714 1 5723
= 3302 3302
spec 5706 5 1361
refl 3302
law 5727
mp 5725 5726 5728
intro 5729
mp 5708 5724 5730
mp 5598 5731 1361
mp 2188 5704 5732
imp 4641 307
imp 1218 5734
all 5735
all 5736
imp 5737 89
imp 2759 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
* 241 127
s 5747
= 239 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 142
= 5 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
= 142 4181
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 4179 5766
imp 5767 89
= 127 4181
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
imp 4179 5773
imp 5774 89
imp 5768 5775
imp 539 5776
all 5777
all 5778
imp 5779 89
imp 5761 5780
imp 5781 89
imp 5782 89
all 5783
imp 5646 384
imp 677 5785
all 5786
= 8 485
imp 5788 89
all 5789
imp 5790 89
imp 5791 591
imp 677 5792
all 5793
* 486 142
s 5795
= 184 5796
imp 5797 89
all 5798
imp 5799 89
* 1 5796
+ 5801 17
= 5 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5800 5807
imp 5808 89
= 240 881
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 879 5814
imp 5815 89
imp 5816 895
imp 1218 5817
all 5818
all 5819
imp 5820 89
imp 5809 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 712 5826
imp 5794 5827
imp 859 5828
imp 712 587
imp 677 5830
all 5831
= 5 5420
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
imp 5418 5837
imp 5838 89
= 485 976
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
imp 974 5844
imp 5845 89
= 127 976
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 974 5851
imp 5852 89
imp 5846 5853
imp 873 5854
all 5855
all 5856
imp 5857 89
imp 5839 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 757 5863
imp 5832 5864
imp 753 5865
all 5866
spec 911 1 1361
spec 910 5 5868
spec 5867 127 5869
spec 5829 17 5870
mp 673 5871 1361
mp 5787 5872 1361
= 5608 17
imp 5874 89
all 5875
imp 5876 89
= 128 5607
imp 5878 89
all 5879
imp 5880 89
+ 376 142
= 143 5882
imp 5883 89
all 5884
imp 5885 89
+ 5882 1
= 5887 5
imp 5888 89
all 5889
imp 5890 89
imp 5891 921
imp 5886 5892
spec 2191 2405 2192
spec 5893 5 5894
+ 17 240
= 5896 2405
spec 5879 240 1361
spec 3364 240 3365
mp 5897 5898 5899
intro 5900
mp 5881 5895 5901
mp 5877 5902 1361
mp 132 5873 5903
= 5218 2424
imp 5905 89
all 5906
imp 5907 89
+ 2429 485
= 17 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5908 5914
imp 5915 89
imp 4664 307
imp 2418 5917
all 5918
all 5919
imp 5920 89
imp 5916 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
spec 5927 1 1361
imp 1015 5775
imp 539 5931
all 5932
all 5933
imp 5934 89
imp 5761 5935
imp 5936 89
spec 5741 17 1361
mp 5761 1361 1361
= 429 491
imp 5940 89
all 5941
imp 5942 89
= 240 4538
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 4536 5948
imp 5949 89
= 142 4538
imp 5951 89
all 5952
imp 5953 89
imp 5954 89
imp 4536 5955
imp 5956 89
imp 5950 5957
imp 5943 5958
= 240 976
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 974 5964
imp 5965 89
imp 5846 5966
imp 2418 5967
all 5968
spec 5969 5 1361
spec 5959 1 5970
mp 539 5971 1361
* 261 540
s 5973
= 7 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 5
= 1154 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5987 5950
imp 5943 5988
imp 4664 5846
imp 2418 5990
all 5991
spec 5992 5 1361
spec 5989 1 5993
mp 539 5994 1361
mp 1015 5995 1361
mp 5768 5972 5996
intro 5997
intro 5998
gen 5999
gen 6000
mp 5934 5939 6001
intro 6002
mp 5937 5938 6003
intro 6004
mp 5743 5930 6005
intro 6006
intro 6007
mp 5779 1361 1361
intro 6009
intro 6010
mp 5781 1361 6011
intro 6012
dne 6013
mp 5779 6008 6014
intro 6015
intro 5939
intro 6017
mp 5781 1361 6018
intro 6019
dne 6020
mp 5761 6016 6021
intro 6022
mp 5782 6023 1361
mp 5929 1361 6024
intro 6025
gen 6026
mp 5784 5904 6027
intro 6028
dne 6029
mp 5746 1361 6030
intro 6031
gen 6032
mp 5642 5733 6033
intro 6034
dne 6035
intro 6036
mp 5598 1361 1361
intro 6038
intro 6039
mp 5600 1361 6040
intro 6041
dne 6042
mp 5598 6037 6043
intro 6044
mp 5593 1361 1361
intro 6046
intro 6047
mp 5600 1361 6048
intro 6049
dne 6050
mp 5593 6045 6051
intro 6052
mp 5601 1361 1361
intro 6054
intro 6055
mp 5603 1361 6056
intro 6057
dne 6058
mp 5601 6053 6059
intro 6060
mp 677 1361 1361
intro 6062
intro 6063
mp 5603 1361 6064
intro 6065
dne 6066
mp 677 6061 6067
intro 6068
mp 5604 6069 1361
mp 5636 1361 6070
intro 6071
gen 6072
mp 5606 5623 6073
intro 6074
dne 6075
gen 6076
gen 6077
gen 6078
gen 6079
mp 1000 5590 6080
intro 6081
= 184 142
imp 6083 89
all 6084
imp 6085 89
imp 983 5775
imp 6086 6087
all 6088
all 6089
imp 6090 89
all 6091
imp 6092 89
imp 712 6093
all 6094
= 25 17
imp 6096 89
all 6097
imp 6098 89
spec 6094 5 1361
spec 107 5 1361
mp 6099 6100 6101
intro 6102
= 184 238
imp 6104 89
all 6105
imp 6106 89
imp 6107 6087
all 6108
all 6109
imp 6110 89
all 6111
imp 6112 89
imp 804 6113
imp 6094 6114
all 6115
= 2 17
imp 6117 89
all 6118
imp 6119 89
imp 375 937
all 6121
all 6122
imp 6123 89
all 6124
imp 6125 89
imp 6120 6126
ind 6094
= 0 300
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 298 6133
imp 6134 89
imp 4188 6135
imp 375 6136
all 6137
all 6138
spec 6124 0 1361
= 184 17
imp 6141 89
all 6142
imp 6143 89
spec 196 5 1361
= 429 0
imp 6146 89
all 6147
imp 6148 89
imp 112 3537
imp 6149 6150
= 239 17
imp 6152 89
all 6153
imp 6154 89
= 239 5
imp 6156 89
all 6157
imp 6158 89
imp 123 6159
imp 6155 6160
all 6161
spec 140 6 1361
spec 6162 0 6163
spec 6151 5 6164
mp 375 6165 1361
spec 112 5 1361
mp 6120 6166 6167
mp 6144 6145 6168
intro 6169
dne 6170
intro 6171
intro 6172
gen 6173
gen 6174
mp 6139 6140 6175
intro 6176
intro 6177
mp 6127 6128 6178
mp 712 1361 1361
= 184 241
imp 6181 89
all 6182
imp 6183 89
imp 1015 895
imp 6184 6185
all 6186
all 6187
imp 6188 89
all 6189
imp 6190 89
imp 4545 89
all 6192
imp 983 89
all 6194
imp 6195 89
= 540 300
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 298 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
all 6206
spec 483 240 1361
spec 6207 142 6208
spec 6196 5 6209
imp 4641 5853
imp 490 6211
all 6212
all 6213
imp 6214 89
all 6215
imp 6216 89
* 238 240
s 6218
= 184 6219
imp 6220 89
all 6221
imp 6222 89
* 1 6219
+ 6224 17
= 5 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6223 6230
imp 6231 89
imp 5966 5853
imp 968 6233
all 6234
all 6235
imp 6236 89
imp 6232 6237
imp 6238 89
imp 6239 89
all 6240
= 356 240
imp 6242 89
all 6243
imp 6244 89
imp 5646 644
imp 677 6246
all 6247
* 241 485
s 6249
= 184 6250
imp 6251 89
all 6252
imp 6253 89
* 1 6250
+ 6255 17
= 5 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
= 485 1008
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 1006 6268
imp 6269 89
= 127 1008
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 1006 6275
imp 6276 89
imp 6270 6277
imp 539 6278
all 6279
all 6280
imp 6281 89
imp 6263 6282
imp 6283 89
imp 6284 89
all 6285
imp 6286 89
imp 5646 6287
imp 6248 6288
imp 6245 6289
= 356 485
imp 6291 89
all 6292
imp 6293 89
imp 712 380
imp 677 6295
all 6296
= 5 5392
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 5391 6302
imp 6303 89
= 376 4634
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 4632 6309
imp 6310 89
= 127 4634
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 4632 6316
imp 6317 89
imp 6311 6318
imp 873 6319
all 6320
all 6321
imp 6322 89
imp 6304 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 5791 6328
imp 6297 6329
imp 6294 6330
all 6331
= 491 881
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 879 6337
imp 6338 89
imp 6339 895
imp 873 6340
all 6341
all 6342
imp 6343 89
imp 869 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 712 6349
imp 862 6350
imp 859 6351
all 6352
all 6353
spec 911 5 1361
spec 6354 127 6355
spec 6332 17 6356
spec 6290 1 6357
mp 753 6358 1361
= 8 376
imp 6360 89
all 6361
imp 6362 89
imp 6363 644
imp 677 6364
spec 6365 1 1361
mp 677 6366 1361
= 143 485
imp 6368 89
all 6369
imp 6370 89
= 25 240
imp 6372 89
all 6373
imp 6374 89
imp 2188 123
imp 6375 6376
spec 139 127 3421
spec 6377 240 6378
mp 757 6379 1361
mp 6371 6380 1361
mp 5791 6367 6381
intro 6382
intro 6383
gen 6384
mp 760 6359 6385
= 3457 142
imp 6387 89
all 6388
imp 6389 89
imp 5679 123
imp 4803 6391
spec 139 485 3421
spec 6392 127 6393
* 238 376
s 6395
= 7 6396
imp 6397 89
all 6398
imp 6399 89
* 1 6396
+ 6401 5
= 491 6402
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 6400 6407
imp 6408 89
= 8 491
imp 6410 89
all 6411
imp 6412 89
imp 6409 6413
= 8 540
imp 6415 89
all 6416
imp 6417 89
imp 1015 6418
all 6419
= 8 1154
imp 6421 89
all 6422
imp 6423 89
imp 5380 6424
all 6425
all 6426
spec 916 485 1361
spec 6427 240 6428
spec 6420 17 6429
spec 6414 1 6430
mp 4545 6431 1361
mp 6363 6394 6432
mp 6390 6433 1361
mp 757 6386 6434
imp 4664 6277
imp 1104 6436
all 6437
all 6438
imp 6439 89
all 6440
imp 6441 89
spec 6440 1 1361
= 5 240
imp 6444 89
= 429 376
imp 6446 89
all 6447
imp 6448 89
= 485 5518
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 5517 6454
imp 6455 89
= 142 5518
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 5517 6461
imp 6462 89
imp 6456 6463
imp 6449 6464
= 240 4634
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 4632 6470
imp 6471 89
imp 6311 6472
imp 1218 6473
all 6474
spec 6475 5 1361
spec 6465 1 6476
mp 968 6477 1361
* 261 1154
s 6479
= 7 6480
imp 6481 89
all 6482
imp 6483 89
* 1 6480
+ 6485 5
= 1531 6486
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6484 6491
imp 6492 89
imp 6493 6456
imp 6449 6494
imp 4688 6311
imp 1218 6496
all 6497
spec 6498 5 1361
spec 6495 1 6499
mp 968 6500 1361
mp 4641 6501 1361
mp 5966 6478 6502
intro 6503
= 25 485
imp 6505 89
all 6506
imp 6507 89
spec 4806 240 4807
spec 4813 240 4814
mp 490 6510 1361
mp 6508 6509 6511
mp 6445 6512 1361
mp 968 6504 6513
mp 5853 1361 6514
intro 6515
* 6 491
s 6517
= 184 6518
imp 6519 89
all 6520
imp 6521 89
* 1 6518
+ 6523 17
= 142 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6522 6529
imp 6530 89
subst 1757 5 240 1361 1759
* 486 540
s 6533
= 7 6534
imp 6535 89
all 6536
imp 6537 89
* 1 6534
+ 6539 5
= 1154 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 6538 6545
imp 6546 89
* 1100 491
s 6548
= 7 6549
imp 6550 89
all 6551
imp 6552 89
* 1 6549
+ 6554 5
= 142 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
= 239 6534
imp 6563 89
all 6564
imp 6565 89
+ 6539 142
= 1154 6567
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
imp 6566 6572
imp 6573 89
* 1100 1154
s 6575
= 2422 6576
imp 6577 89
all 6578
imp 6579 89
* 1 6576
+ 6581 240
= 1531 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6580 6587
imp 6588 89
= 7 6576
imp 6590 89
all 6591
imp 6592 89
+ 6581 5
= 1531 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 6593 6599
imp 6600 89
= 142 1
imp 6601 6602
imp 6589 6603
* 2457 1531
s 6605
= 184 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 17
= 2300 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
= 7 6606
imp 6620 89
all 6621
imp 6622 89
+ 6611 5
= 2300 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6623 6629
imp 6630 89
imp 6631 119
imp 6619 6632
all 6633
* 261 2300
s 6635
= 184 6636
imp 6637 89
all 6638
imp 6639 89
* 1 6636
+ 6641 17
= 2359 6642
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 6640 6647
imp 6648 89
= 7 6636
imp 6650 89
all 6651
imp 6652 89
+ 6641 5
= 2359 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6661 119
imp 6649 6662
all 6663
all 6664
= 2490 329
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 327 6670
imp 6671 89
= 2490 341
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 340 6677
imp 6678 89
imp 6679 119
imp 6672 6680
all 6681
all 6682
all 6683
spec 354 540 1361
spec 6684 491 6685
spec 6665 240 6686
spec 6634 127 6687
spec 6604 1 6688
mp 6574 6689 1361
mp 6547 6690 1361
subst 6562 127 1 6691 1361
intro 6692
* 6 1154
s 6694
= 184 6695
imp 6696 89
all 6697
imp 6698 89
* 1 6695
+ 6700 17
= 1531 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6699 6706
imp 6707 89
= 1 485
refl 240
law 6710
subst 6709 240 5 6532 6711
subst 6708 5 240 6712 1361
mp 6547 6693 6713
subst 6531 240 5 6532 6714
mp 5853 1361 6715
intro 6716
mp 6445 6516 6717
intro 6718
dne 6719
intro 6720
intro 6721
gen 6722
gen 6723
mp 6214 6443 6724
intro 6725
intro 6726
mp 6236 1361 1361
intro 6728
intro 6729
mp 6238 1361 6730
intro 6731
dne 6732
mp 6236 6727 6733
intro 6734
mp 6232 1361 1361
intro 6736
intro 6737
mp 6238 1361 6738
intro 6739
dne 6740
mp 6232 6735 6741
intro 6742
mp 6239 6743 1361
mp 6442 1361 6744
intro 6745
gen 6746
mp 6241 6435 6747
intro 6748
dne 6749
mp 6217 1361 6750
intro 6751
gen 6752
mp 6193 6210 6753
intro 6754
dne 6755
mp 6191 1361 6756
intro 6757
gen 6758
mp 6092 6180 6759
intro 6760
dne 6761
intro 6762
= 25 183
imp 6764 89
all 6765
imp 6766 89
imp 201 123
imp 6767 6768
spec 139 208 3421
spec 6769 17 6770
mp 117 6771 3517
mp 804 6772 1361
mp 712 6763 6773
intro 6774
intro 6775
gen 6776
mp 6116 6179 6777
mp 6095 6103 6778
intro 6779
intro 6780
intro 6781
gen 6782
gen 6783
gen 6784
gen 6785
mp 950 6082 6786
intro 6787
mp 304 1361 1361
intro 6789
intro 6790
mp 306 1361 6791
intro 6792
dne 6793
+ 5 299
= 6795 142
spec 6373 299 1361
* 5 323
+ 17 6798
= 6799 1
= 1 240
refl 142
law 6802
subst 6801 142 300 1361 6803
= 25 42
spec 15 5 1361
spec 6805 299 6806
subst 6800 300 142 6804 6807
mp 6796 6797 6808
intro 6809
mp 6375 1361 6810
intro 6811
gen 6812
mp 303 6794 6813
intro 6814
dne 6815
intro 6816
gen 6817
gen 6818
gen 6819
gen 6820
mp 917 6788 6821
intro 6822
= 7 142
imp 6824 89
all 6825
imp 6826 89
* 6 240
s 6828
* 6829 1
* 6219 17
s 6831
= 6830 6832
imp 6833 89
all 6834
imp 6835 89
imp 6827 6836
all 6837
imp 6838 89
all 6839
imp 219 587
imp 677 6841
all 6842
* 6 485
s 6844
* 6845 1
* 4532 17
s 6847
= 6846 6848
imp 6849 89
all 6850
imp 6851 89
imp 804 6852
all 6853
imp 6854 89
all 6855
imp 6856 89
imp 6843 6857
imp 753 6858
spec 821 17 1361
spec 6859 5 6860
mp 859 6861 1361
mp 862 6862 1361
= 429 6219
imp 6864 89
all 6865
imp 6866 89
+ 6224 127
= 5 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6867 6873
imp 6874 89
imp 983 5853
imp 968 6876
all 6877
all 6878
imp 6879 89
imp 6875 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
* 323 5
s 6886
* 322 240
+ 6888 17
* 6887 6889
+ 240 6890
= 6891 329
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 327 6896
imp 6897 89
* 6250 127
s 6899
* 6249 376
+ 6901 142
* 6900 6902
+ 376 6903
= 6904 881
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 879 6909
imp 6910 89
imp 888 6911
imp 873 6912
all 6913
all 6914
imp 6915 89
imp 6898 6916
imp 6917 89
s 308
* 293 142
+ 6920 5
* 6919 6921
+ 142 6922
spec 6883 6923 1361
= 25 322
imp 6925 89
all 6926
imp 6927 89
imp 136 4812
spec 190 5 1361
spec 6929 293 6930
= 143 322
imp 6932 89
all 6933
imp 6934 89
= 25 142
imp 6936 89
all 6937
imp 6938 89
= 128 240
imp 6940 89
all 6941
imp 6942 89
imp 2188 136
imp 6943 6944
imp 123 921
imp 2969 6946
all 6947
spec 140 5 1361
spec 6948 127 6949
spec 6945 293 6950
mp 6939 6951 1361
+ 4401 1
= 6953 322
imp 6954 89
all 6955
imp 6956 89
= 143 4401
imp 6958 89
all 6959
imp 6960 89
* 51 240
= 2180 6962
imp 6963 89
all 6964
imp 6965 89
+ 6962 1
= 6967 5
imp 6968 89
all 6969
imp 6970 89
imp 6971 2188
imp 6966 6972
spec 3512 4378 3513
spec 6973 293 6974
= 127 4378
imp 6602 2188
spec 125 127 1361
spec 6977 4378 6978
= 1 4401
spec 56 127 1361
refl 4378
law 6982
subst 6980 4378 127 6981 6983
mp 6976 6979 6984
mp 6961 6975 6985
= 356 261
imp 6987 89
all 6988
imp 6989 89
= 356 238
imp 6991 89
all 6992
imp 6993 89
= 6967 246
imp 6995 89
all 6996
imp 6997 89
imp 2188 6998
imp 6994 6999
= 356 241
imp 7001 89
all 7002
imp 7003 89
+ 4416 1
= 7005 557
imp 7006 89
all 7007
imp 7008 89
imp 123 7009
imp 7004 7010
all 7011
= 7005 163
imp 7013 89
all 7014
imp 7015 89
imp 123 7016
imp 859 7017
all 7018
all 7019
spec 172 51 1361
spec 7020 183 7021
spec 7012 127 7022
spec 7000 127 7023
spec 460 17 1361
mp 6990 7024 7025
mp 3432 7026 3476
mp 6957 6986 7027
mp 6935 6952 7028
mp 6928 6931 7029
mp 327 1361 7030
* 1 6921
+ 7032 142
* 7033 294
+ 7034 5
= 6923 7035
spec 6893 7033 1361
s 836
* 7038 6889
+ 240 7039
* 1 6889
+ 7041 240
* 7042 323
+ 7043 17
= 7040 7044
* 6219 1
s 7046
* 6218 485
+ 7048 5
* 7047 7049
+ 485 7050
* 1 7049
+ 7052 485
* 7053 6219
+ 7054 5
= 7051 7055
all 7056
* 6250 1
s 7058
* 6249 17
+ 7060 5
* 7059 7061
+ 17 7062
* 1 7061
+ 7064 17
* 7065 6250
+ 7066 5
= 7063 7067
all 7068
all 7069
spec 834 293 1361
spec 7070 142 7071
spec 7057 5 7072
spec 7045 1 7073
mp 7036 7037 7074
intro 7075
mp 6895 7031 7076
intro 7077
mp 6898 1361 7078
* 875 1
= 7080 6903
imp 7081 89
all 7082
imp 7083 89
* 5355 1
= 7085 5
imp 7086 89
all 7087
imp 7088 89
+ 491 5
= 7090 5392
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 5391 7095
imp 7096 89
imp 7089 7097
imp 5399 7098
+ 7048 127
* 6832 7100
= 184 5401
imp 7102 89
all 7103
imp 7104 89
+ 5406 17
= 540 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
imp 7105 7111
imp 7112 89
* 5401 1
= 7114 5
imp 7115 89
all 7116
imp 7117 89
+ 540 5
= 7119 7106
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7105 7124
imp 7125 89
imp 7118 7126
imp 7113 7127
all 7128
= 184 5974
imp 7130 89
all 7131
imp 7132 89
+ 5979 17
= 1154 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7133 7139
imp 7140 89
* 5974 1
= 7142 5
imp 7143 89
all 7144
imp 7145 89
+ 1154 5
= 7147 7134
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7133 7152
imp 7153 89
imp 7146 7154
imp 7141 7155
all 7156
all 7157
= 1531 329
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 327 7163
imp 7164 89
+ 1531 5
= 7166 329
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 327 7171
imp 7172 89
imp 840 7173
imp 7165 7174
all 7175
all 7176
all 7177
spec 854 485 1361
spec 7178 240 7179
spec 7158 5 7180
spec 7129 1 7181
spec 7099 7101 7182
mp 888 7183 1361
= 7080 6900
imp 7185 89
all 7186
imp 7187 89
* 486 376
s 7189
* 7190 142
s 7191
= 7085 7192
imp 7193 89
all 7194
imp 7195 89
* 7192 5
= 7085 7197
imp 7198 89
all 7199
imp 7200 89
imp 7196 7201
= 7114 17
imp 7203 89
all 7204
imp 7205 89
= 7114 69
imp 7207 89
all 7208
imp 7209 89
imp 7206 7210
all 7211
spec 697 6829 1361
spec 7212 6832 7213
spec 7202 7100 7214
= 7 485
imp 7216 89
all 7217
imp 7218 89
* 6 376
s 7220
* 7221 1
= 7222 7192
imp 7223 89
all 7224
imp 7225 89
imp 7219 7226
spec 7227 5 1361
mp 873 7228 1361
mp 7188 7215 7229
mp 7084 7184 7230
intro 7231
intro 7232
gen 7233
gen 7234
mp 6915 7079 7235
intro 7236
mp 6918 6924 7237
intro 7238
mp 6885 1361 7239
intro 7240
gen 7241
mp 6840 6863 7242
intro 7243
dne 7244
intro 7245
intro 7246
intro 7247
gen 7248
gen 7249
gen 7250
gen 7251
mp 912 6823 7252
intro 7253
mp 327 1361 1361
intro 7255
intro 7256
mp 335 1361 7257
intro 7258
dne 7259
mp 327 1361 7260
mp 333 1361 1361
intro 7262
intro 7263
mp 335 1361 7264
intro 7265
dne 7266
= 3447 6868
imp 7268 89
all 7269
imp 7270 89
= 7046 17
imp 7272 89
all 7273
+ 6255 142
= 2266 7275
imp 7276 89
all 7277
imp 7278 89
* 8 6219
+ 7280 127
= 3447 7281
spec 7277 8 1361
* 18 6250
+ 7284 142
= 3363 7285
* 5 6219
+ 7287 127
= 1 376
refl 485
law 7290
subst 7289 485 7288 1361 7291
* 17 6250
+ 7293 142
+ 7294 1
= 7295 7285
= 1 127
* 6250 5
= 1 7298
refl 7046
law 7300
subst 7299 7046 17 1361 7301
refl 17
law 7303
subst 7297 17 7046 7302 7304
+ 7294 7298
= 7306 1
* 142 240
* 1 7308
* 1 240
* 5 7308
* 5 240
+ 7312 127
+ 7311 7313
+ 5 7314
+ 7310 7315
+ 7309 7316
+ 1 7317
= 1 7285
= 7285 1
+ 7311 7312
+ 5 7321
+ 7310 7322
+ 7309 7323
+ 1 7324
+ 7325 127
* 240 485
* 5 7327
* 5 485
* 17 7327
* 17 485
+ 7330 7331
+ 17 7332
+ 7329 7333
+ 7328 7334
+ 5 7335
+ 7336 142
= 7337 1
+ 7324 127
+ 1 7339
+ 7335 142
+ 5 7341
= 7342 8
= 7341 1
+ 7323 127
+ 7309 7345
+ 7334 142
+ 7328 7347
+ 7328 1
= 7348 7349
= 7347 1
+ 7322 127
+ 7310 7352
+ 7333 142
+ 7329 7354
+ 7329 1
= 7355 7356
= 7354 1
+ 7321 127
+ 5 7359
+ 7332 142
+ 17 7361
= 7362 25
+ 7332 1
+ 7331 1
+ 7330 7365
= 7364 7366
* 485 376
* 127 7368
+ 7369 5
+ 7370 1
+ 7369 8
= 7371 7372
all 7373
spec 23 7311 1361
spec 7374 7312 7375
spec 7367 127 7376
refl 7360
law 7378
subst 7363 7359 7314 7377 7379
+ 7333 1
+ 17 7364
= 7381 7382
+ 127 8
= 174 7384
all 7385
spec 23 5 1361
spec 7386 7321 7387
spec 7383 127 7388
subst 7358 7360 7315 7380 7389
refl 7353
law 7391
subst 7357 7352 7315 7390 7392
+ 7334 1
+ 7329 7381
= 7394 7395
* 17 376
+ 7397 5
+ 7398 1
+ 7397 8
= 7399 7400
all 7401
spec 23 7310 1361
spec 7402 7322 7403
spec 7396 127 7404
subst 7351 7353 7316 7393 7405
refl 7346
law 7407
subst 7350 7345 7316 7406 7408
+ 7335 1
+ 7328 7394
= 7410 7411
* 17 7368
+ 7413 5
+ 7414 1
+ 7413 8
= 7415 7416
all 7417
spec 23 7309 1361
spec 7418 7323 7419
spec 7412 127 7420
subst 7344 7346 7317 7409 7421
refl 7340
law 7423
subst 7343 7339 7317 7422 7424
+ 7336 1
+ 5 7410
= 7426 7427
spec 23 1 1361
spec 22 7324 7429
spec 7428 127 7430
subst 7338 7340 7318 7425 7431
= 7285 3597
= 7284 1
+ 7308 240
+ 51 7435
* 13 7436
+ 5 17
+ 7327 485
+ 51 7439
* 7438 7440
= 7441 1
+ 7309 7310
+ 1 7443
+ 7444 7322
+ 7328 7329
+ 5 7446
+ 7447 7333
= 7448 1
+ 7443 7322
+ 1 7450
+ 7446 7333
+ 5 7452
= 7453 8
+ 7446 1
+ 7328 7356
= 7455 7456
spec 7418 7310 7419
spec 7457 7322 7458
refl 7451
law 7460
subst 7454 7450 7324 7459 7461
+ 7447 1
+ 5 7455
= 7463 7464
spec 22 7443 7429
spec 7465 7322 7466
subst 7449 7451 7325 7462 7467
* 1 7436
* 5 7436
+ 7469 7470
* 5 7440
* 17 7440
+ 7472 7473
= 7474 1
+ 7444 7470
+ 7447 7473
= 7477 7463
= 7473 1
* 5 51
* 5 7435
+ 7480 7481
* 17 51
* 17 7439
+ 7483 7484
= 7485 1
+ 5 7481
+ 17 7484
= 7488 25
+ 7327 1
* 17 7490
+ 7330 70
= 7491 7492
* 127 8
+ 163 686
= 7494 7495
all 7496
spec 74 5 1361
spec 7497 7308 7498
spec 7493 240 7499
refl 7487
law 7501
subst 7489 7481 7321 7500 7502
+ 1 7484
= 7485 7504
spec 53 5 1361
refl 7482
law 7507
subst 7505 7480 5 7506 7508
subst 7486 7487 7322 7503 7509
* 17 356
+ 7483 70
= 7511 7512
spec 7497 51 7498
spec 7513 7435 7514
subst 7479 7482 7322 7510 7515
refl 7476
law 7517
subst 7478 7470 7322 7516 7518
+ 1 7473
= 7474 7520
= 7472 1
* 1 7435
+ 52 7523
* 5 7439
+ 7480 7525
= 7526 1
+ 1 7523
+ 5 7525
= 7529 8
* 5 7490
+ 7328 59
= 7531 7532
spec 74 1 1361
spec 73 7308 7534
spec 7533 240 7535
refl 7528
law 7537
subst 7530 7523 7443 7536 7538
+ 1 7525
= 7526 7540
spec 53 1 1361
refl 7524
law 7543
subst 7541 52 1 7542 7544
subst 7527 7528 7444 7539 7545
* 5 356
+ 7480 59
= 7547 7548
spec 73 51 7534
spec 7549 7435 7550
subst 7522 7524 7444 7546 7551
refl 7471
law 7553
subst 7521 7469 7444 7552 7554
subst 7475 7476 7445 7519 7555
* 7438 1
+ 59 70
= 7557 7558
spec 80 1 1361
spec 79 5 7560
spec 7559 7436 7561
subst 7442 7471 7445 7556 7562
subst 7442 7445 7325 7468 7563
* 13 6219
* 7438 6250
= 7566 7557
= 6250 1
+ 7435 51
+ 7439 51
= 7570 1
+ 51 240
+ 7308 7572
+ 7327 356
+ 51 7490
= 7574 7575
+ 7368 8
+ 7368 1
+ 5 7578
= 7577 7579
all 7580
spec 34 7308 1361
spec 7581 51 7582
spec 7576 240 7583
+ 7308 3289
+ 485 51
+ 7327 7586
= 7587 7490
+ 1 485
= 3352 7589
spec 15 240 1361
spec 7590 51 7591
refl 7585
law 7593
subst 7588 3289 7572 7592 7594
+ 7439 1
+ 7327 3352
= 7596 7597
+ 7368 5
+ 7599 1
= 7600 7577
all 7601
spec 23 7308 1361
spec 7602 240 7603
spec 7598 51 7604
subst 7571 7585 7573 7595 7605
subst 7571 7573 7436 7584 7606
s 7435
= 1 7570
+ 7435 0
s 7610
+ 7439 0
s 7612
= 7613 208
add0 7435
law 7615
refl 7611
law 7617
subst 7614 7610 7435 7616 7618
addS 7435 0
law 7620
subst 7571 7611 7608 7619 7621
refl 7569
law 7623
subst 7609 7569 7608 7622 7624
= 6250 208
= 6249 1
* 3275 240
* 7572 485
= 7629 1
+ 240 7308
spec 7590 7308 7591
+ 6962 7308
* 51 485
+ 7634 7327
+ 1 7327
= 7635 7636
spec 56 240 1361
refl 7633
law 7639
subst 7637 6962 240 7638 7640
* 7572 1
* 240 1
+ 55 7643
= 7642 7644
+ 51 5
* 7646 1
+ 55 59
= 7647 7648
all 7649
spec 80 51 1361
spec 7650 142 7651
spec 7645 240 7652
subst 7630 7633 7631 7641 7653
subst 7630 7631 7435 7632 7654
* 1 485
= 6249 7656
= 241 1
= 1 3289
= 3289 1
+ 142 0
s 7661
= 2706 208
add0 142
law 7664
refl 7662
law 7666
subst 7663 7661 142 7665 7667
addS 142 0
law 7669
subst 7660 7662 238 7668 7670
refl 3287
law 7672
subst 7659 3287 238 7671 7673
subst 7658 3287 3275 3295 7674
refl 6218
law 7676
subst 7657 238 3275 7675 7677
subst 7627 7628 7435 7655 7678
refl 6219
law 7680
subst 7626 6218 7435 7679 7681
subst 7568 7608 7569 7625 7682
subst 7568 7569 7436 7607 7683
refl 7565
law 7685
subst 7567 6219 7436 7684 7686
= 7284 6255
spec 6805 1 6806
refl 7280
law 7690
subst 7688 8 13 7689 7691
subst 7434 7565 7437 7687 7692
subst 7434 7437 7325 7564 7693
refl 7281
law 7695
subst 7433 7280 7325 7694 7696
subst 7320 7326 7318 7432 7697
subst 7319 7281 7318 7698 7696
+ 7315 7444
+ 7331 142
+ 7330 7701
+ 17 7702
+ 7703 7447
= 7704 1
+ 7310 7314
+ 7309 7706
+ 1 7707
+ 5 7708
+ 7329 7702
+ 7328 7710
+ 5 7711
+ 17 7712
= 7713 1
+ 5 7707
+ 1 7715
+ 17 7711
+ 5 7717
= 7718 8
= 7717 1
+ 5 7706
+ 7309 7721
+ 17 7710
+ 7328 7723
= 7724 7349
+ 17 7356
+ 7329 25
= 7726 7727
+ 5 128
= 7384 7729
all 7730
spec 34 5 1361
spec 7731 7310 7732
spec 7728 7314 7733
refl 7722
law 7735
subst 7725 7721 7316 7734 7736
+ 17 7349
+ 7328 25
= 7738 7739
spec 7731 7309 7732
spec 7740 7706 7741
subst 7720 7722 7317 7737 7742
refl 7716
law 7744
subst 7719 7715 7317 7743 7745
spec 7731 1 7732
spec 32 7707 7747
subst 7714 7716 7318 7746 7748
+ 7314 7444
+ 5 7750
+ 7702 7447
+ 17 7752
= 7753 25
= 7752 1
+ 7310 7313
+ 7309 7756
+ 1 7757
+ 7311 7758
+ 7329 7701
+ 7328 7760
+ 5 7761
+ 7330 7762
= 7763 1
+ 7311 7757
+ 1 7765
+ 7330 7761
+ 5 7767
= 7768 8
= 7767 1
+ 7311 7756
+ 7309 7771
+ 7330 7760
+ 7328 7773
= 7774 7349
+ 7330 7356
+ 7330 1
+ 7329 7777
= 7776 7778
+ 7369 1
+ 5 7780
= 7372 7781
all 7782
spec 34 7311 1361
spec 7783 7310 7784
spec 7779 7313 7785
refl 7772
law 7787
subst 7775 7771 7706 7786 7788
+ 7330 7349
+ 7328 7777
= 7790 7791
spec 7783 7309 7784
spec 7792 7756 7793
subst 7770 7772 7707 7789 7794
refl 7766
law 7796
subst 7769 7765 7707 7795 7797
+ 7330 8
+ 5 7777
= 7799 7800
spec 7783 1 7784
spec 7801 7757 7802
subst 7764 7766 7708 7798 7803
+ 7313 7444
+ 7311 7805
+ 7701 7447
+ 7330 7807
= 7808 7777
= 7807 1
+ 7310 127
+ 7309 7811
+ 1 7812
+ 7312 7813
+ 7329 142
+ 7328 7815
+ 5 7816
+ 7331 7817
= 7818 1
+ 7312 7812
+ 1 7820
+ 7331 7816
+ 5 7822
= 7823 8
= 7822 1
+ 7312 7811
+ 7309 7826
+ 7331 7815
+ 7328 7828
= 7829 7349
+ 7331 7356
+ 7329 7365
= 7831 7832
* 127 376
+ 7834 8
+ 7834 1
+ 5 7836
= 7835 7837
all 7838
spec 34 7312 1361
spec 7839 7310 7840
spec 7833 127 7841
refl 7827
law 7843
subst 7830 7826 7756 7842 7844
+ 7331 7349
+ 7328 7365
= 7846 7847
spec 7839 7309 7840
spec 7848 7811 7849
subst 7825 7827 7757 7845 7850
refl 7821
law 7852
subst 7824 7820 7757 7851 7853
+ 7331 8
+ 5 7365
= 7855 7856
spec 7839 1 7840
spec 7857 7812 7858
subst 7819 7821 7758 7854 7859
+ 127 7444
+ 7312 7861
+ 142 7447
+ 7331 7863
= 7864 7365
= 7863 1
+ 127 7443
+ 1 7867
+ 142 7446
+ 5 7869
= 7870 8
= 7869 1
+ 127 7310
+ 7309 7873
+ 142 7329
+ 7328 7875
= 7876 7349
spec 3598 7310 3599
refl 7874
law 7879
subst 7877 7873 7811 7878 7880
+ 142 7349
+ 7328 143
= 7882 7883
spec 3610 7309 3611
spec 7884 7310 7885
subst 7872 7874 7812 7881 7886
refl 7868
law 7888
subst 7871 7867 7812 7887 7889
spec 3610 1 3611
spec 3282 7443 7891
subst 7866 7868 7813 7890 7892
refl 7862
law 7894
subst 7865 7861 7813 7893 7895
+ 7701 1
+ 7331 143
= 7897 7898
+ 7834 5
+ 7900 1
= 7901 7835
all 7902
spec 23 7312 1361
spec 7903 127 7904
spec 7899 7444 7905
subst 7810 7862 7814 7896 7906
subst 7810 7814 7758 7860 7907
refl 7806
law 7909
subst 7809 7805 7758 7908 7910
+ 7702 1
+ 7330 7897
= 7912 7913
spec 7374 7313 7375
spec 7914 7444 7915
subst 7755 7806 7759 7911 7916
subst 7755 7759 7708 7804 7917
refl 7751
law 7919
subst 7754 7750 7708 7918 7920
+ 7703 1
+ 17 7912
= 7922 7923
spec 7386 7314 7387
spec 7924 7444 7925
subst 7705 7751 7709 7921 7926
subst 7705 7709 7318 7749 7927
+ 7315 7046
+ 7703 7298
= 7930 7922
= 7298 1
* 7436 1
* 7440 5
= 7934 1
* 7435 1
+ 55 7936
* 7439 5
+ 357 7938
= 7939 1
+ 1 7936
+ 5 7938
= 7942 8
= 7938 1
* 7308 1
+ 7945 7643
* 7327 5
* 485 5
+ 7947 7948
= 7949 1
+ 7309 7643
+ 7328 7948
= 7952 7349
* 485 1
= 7954 7656
spec 66 240 1361
spec 7955 1 7956
refl 7951
law 7958
subst 7953 7643 7310 7957 7959
+ 1 7948
= 7949 7961
= 7947 1
* 142 7310
* 240 7329
= 7965 1
* 1 142
* 7967 240
* 7312 1
* 5 7643
= 7969 7970
spec 86 1 1361
spec 85 142 7972
spec 7971 240 7973
* 142 1
* 7975 240
* 240 5
* 7977 485
= 7978 7656
= 7643 7310
spec 66 142 1361
spec 7980 1 7981
refl 7976
law 7983
subst 7979 7975 7967 7982 7984
= 1 7978
* 7977 1
* 240 59
= 7987 7988
* 7948 1
* 485 59
= 7990 7991
all 7992
spec 86 142 1361
spec 7993 1 7994
spec 7989 240 7995
subst 7986 7976 7964 7996 7984
subst 7966 7976 7968 7985 7997
subst 7966 7968 7309 7974 7998
* 142 7643
* 240 7948
= 8001 7643
refl 8000
law 8003
subst 8002 7643 7310 7957 8004
* 7327 1
* 240 7954
= 8006 8007
spec 7993 240 7994
spec 8008 1 8009
subst 7963 8000 7964 8005 8010
subst 7963 7964 7309 7999 8011
refl 7946
law 8013
subst 7962 7945 7309 8012 8014
subst 7950 7951 7443 7960 8015
* 7439 1
+ 8006 7954
= 8017 8018
* 7599 1
* 7368 1
+ 8021 59
= 8020 8022
all 8023
spec 80 7308 1361
spec 8024 240 8025
spec 8019 1 8026
subst 7944 7946 7443 8016 8027
refl 7941
law 8029
subst 7943 7936 7443 8028 8030
+ 1 7938
= 7939 8032
spec 56 1 1361
refl 7937
law 8035
subst 8033 55 1 8034 8036
subst 7940 7941 7444 8031 8037
* 7440 1
+ 55 8017
= 8039 8040
spec 7650 7435 7651
spec 8041 1 8042
subst 7935 7937 7444 8038 8043
= 7298 64
subst 8045 6219 7436 7684 7301
subst 7932 7933 7444 8044 8046
refl 7929
law 8048
subst 7931 7046 7444 8047 8049
+ 1 7298
= 7306 8051
= 7294 1
= 7294 3597
= 7293 1
= 7293 70
refl 7287
law 8057
subst 8056 6219 7436 7684 8058
subst 8055 7470 7322 7516 8059
refl 7288
law 8061
subst 8054 7287 7322 8060 8062
subst 8053 7352 7315 7390 8063
+ 7288 7046
refl 8065
law 8066
subst 8052 7288 7315 8064 8067
subst 7307 7929 7700 8050 8068
subst 7307 7700 7318 7928 8069
subst 7307 7318 7281 7699 8070
subst 7296 7046 17 7305 8071
subst 7286 7288 485 7292 8072
mp 7282 7283 8073
intro 8074
mp 7279 1361 8075
intro 8076
gen 8077
mp 7274 1361 8078
intro 8079
dne 8080
mp 7271 1361 8081
intro 8082
gen 8083
mp 332 7267 8084
intro 8085
dne 8086
mp 845 7261 8087
intro 8088
intro 8089
intro 8090
gen 8091
gen 8092
gen 8093
gen 8094
gen 8095
mp 855 7254 8096
intro 8097
* 142 127
+ 8099 17
* 951 8100
+ 127 8101
= 8102 1
* 5 127
* 1 8104
* 17 127
* 1 8106
* 127 127
* 17 8108
* 1 8109
+ 17 8106
+ 5 8111
+ 8110 8112
+ 8107 8113
+ 8105 8114
+ 64 8115
* 5 8100
+ 8117 127
* 8118 238
+ 8119 17
= 1 8120
= 8120 1
+ 8110 8111
+ 8107 8123
+ 8105 8124
+ 64 8125
+ 8126 5
* 5 17
* 17 142
* 5 8129
* 127 142
* 5 8131
* 142 142
* 127 8133
* 5 8134
+ 127 8131
+ 8135 8136
+ 8132 8137
+ 8130 8138
+ 8128 8139
+ 8140 17
= 8141 1
+ 8125 5
+ 64 8143
+ 8139 17
+ 8128 8145
+ 8128 1
= 8146 8147
= 8145 1
+ 8124 5
+ 8105 8150
+ 8138 17
+ 8130 8152
+ 8130 1
= 8153 8154
= 8152 1
+ 8123 5
+ 8107 8157
+ 8137 17
+ 8132 8159
+ 8132 1
= 8160 8161
= 8159 1
+ 8111 5
+ 8110 8164
+ 8136 17
+ 8135 8166
+ 8135 1
= 8167 8168
= 8166 1
+ 5 8106
+ 17 8171
+ 127 25
+ 17 128
= 8173 8174
spec 3283 5 3284
spec 8175 8106 8176
+ 8106 5
+ 17 8178
+ 8131 17
+ 127 8180
= 8181 128
+ 8131 1
+ 1 8131
= 8183 8184
spec 15 8106 1361
spec 8185 5 8186
refl 8179
law 8188
subst 8182 8178 8171 8187 8189
+ 8136 1
+ 127 8183
= 8191 8192
spec 3305 8106 3306
spec 8193 5 8194
subst 8170 8179 8172 8190 8195
subst 8170 8172 8112 8177 8196
refl 8165
law 8198
subst 8169 8164 8112 8197 8199
+ 8137 1
+ 8135 8191
= 8201 8202
* 240 240
* 142 8204
* 17 8205
+ 8206 5
+ 8207 1
+ 8206 8
= 8208 8209
all 8210
spec 23 8110 1361
spec 8211 8111 8212
spec 8203 5 8213
subst 8163 8165 8113 8200 8214
refl 8158
law 8216
subst 8162 8157 8113 8215 8217
+ 8138 1
+ 8132 8201
= 8219 8220
* 17 7308
+ 8222 5
+ 8223 1
+ 8222 8
= 8224 8225
all 8226
spec 23 8107 1361
spec 8227 8123 8228
spec 8221 5 8229
subst 8156 8158 8114 8218 8230
refl 8151
law 8232
subst 8155 8150 8114 8231 8233
+ 8139 1
+ 8130 8219
= 8235 8236
* 127 240
* 17 8238
+ 8239 5
+ 8240 1
+ 8239 8
= 8241 8242
all 8243
spec 23 8105 1361
spec 8244 8124 8245
spec 8237 5 8246
subst 8149 8151 8115 8234 8247
refl 8144
law 8249
subst 8148 8143 8115 8248 8250
+ 8140 1
+ 8128 8235
= 8252 8253
+ 8178 1
+ 8106 8
= 8255 8256
all 8257
spec 23 64 1361
spec 8258 8125 8259
spec 8254 5 8260
subst 8142 8144 8116 8251 8261
= 8120 42
= 8119 1
+ 8107 17
+ 64 8265
* 8266 3339
+ 8132 127
+ 8128 8268
* 8269 3275
= 8270 1
+ 64 8105
+ 8272 8124
+ 8128 8130
+ 8274 1
+ 8128 8154
= 8275 8276
spec 8258 8105 8259
spec 8277 8124 8278
* 64 3339
* 8265 3339
+ 8280 8281
* 8128 3275
* 8268 3275
+ 8283 8284
= 8285 1
+ 8272 8281
+ 8274 8284
= 8288 8275
= 8284 1
+ 8107 8110
+ 8291 8111
+ 8132 8135
+ 8293 1
+ 8132 8168
= 8294 8295
spec 8227 8110 8228
spec 8296 8111 8297
* 8107 3339
* 17 3339
+ 8299 8300
* 8132 3275
* 127 3275
+ 8302 8303
= 8304 1
+ 8291 8300
+ 8293 8303
= 8307 8294
= 8303 1
+ 7483 8106
* 127 51
+ 8311 8131
= 8312 8184
spec 53 17 1361
refl 8310
law 8315
subst 8313 7483 17 8314 8316
* 127 356
+ 8311 686
= 8318 8319
* 142 8
+ 2195 7975
= 8321 8322
all 8323
spec 74 17 1361
spec 8324 51 8325
spec 8320 127 8326
subst 8309 8310 8111 8317 8327
refl 8306
law 8329
subst 8308 8300 8111 8328 8330
+ 1 8303
= 8304 8332
= 8302 1
* 8107 51
* 8107 127
+ 8335 8336
* 8132 51
* 8132 142
+ 8338 8339
= 8340 1
+ 8107 8336
+ 8132 8339
= 8343 8161
= 8339 1
* 8106 127
* 1 8346
* 8131 142
* 5 8348
= 8349 59
* 8131 1
* 127 7975
= 8351 8352
* 2195 1
* 142 59
= 8354 8355
all 8356
spec 86 17 1361
spec 8357 127 8358
spec 8353 127 8359
refl 8347
law 8361
subst 8350 8346 8109 8360 8362
* 8132 1
* 5 8351
= 8364 8365
spec 85 8106 7972
spec 8366 127 8367
subst 8345 8347 8110 8363 8368
refl 8342
law 8370
subst 8344 8336 8110 8369 8371
+ 1 8339
= 8340 8373
spec 53 8107 1361
refl 8337
law 8376
subst 8374 8335 8107 8375 8377
subst 8341 8342 8291 8372 8378
* 8132 356
+ 8338 8364
= 8380 8381
* 8222 8
* 8222 5
* 8222 1
+ 8384 8385
= 8383 8386
all 8387
spec 74 8107 1361
spec 8388 51 8389
spec 8382 127 8390
subst 8334 8337 8291 8379 8391
refl 8301
law 8393
subst 8333 8299 8291 8392 8394
subst 8305 8306 8292 8331 8395
* 8268 1
+ 8364 686
= 8397 8398
* 8223 1
+ 8385 59
= 8400 8401
all 8402
spec 80 8107 1361
spec 8403 17 8404
spec 8399 3339 8405
subst 8290 8301 8292 8396 8406
subst 8290 8292 8124 8298 8407
refl 8287
law 8409
subst 8289 8281 8124 8408 8410
+ 1 8284
= 8285 8412
= 8283 1
* 64 51
* 64 127
+ 8415 8416
* 8128 51
* 8128 142
+ 8418 8419
= 8420 1
+ 64 8416
+ 8128 8419
= 8423 8147
* 8128 1
* 5 70
= 8425 8426
spec 85 5 7972
spec 8427 127 8428
refl 8422
law 8430
subst 8424 8416 8105 8429 8431
+ 1 8419
= 8420 8433
spec 53 64 1361
refl 8417
law 8436
subst 8434 8415 64 8435 8437
subst 8421 8422 8272 8432 8438
* 8128 356
+ 8418 8425
= 8440 8441
* 8106 8
* 8106 5
* 8106 1
+ 8444 8445
= 8443 8446
all 8447
spec 74 64 1361
spec 8448 51 8449
spec 8442 127 8450
subst 8414 8417 8272 8439 8451
refl 8282
law 8453
subst 8413 8280 8272 8452 8454
subst 8286 8287 8273 8411 8455
* 8269 1
+ 8425 8397
= 8457 8458
* 8178 1
+ 8445 59
= 8460 8461
all 8462
spec 80 64 1361
spec 8463 8265 8464
spec 8459 3339 8465
subst 8271 8282 8273 8456 8466
subst 8271 8273 8126 8279 8467
* 8266 261
* 8269 238
= 8470 8457
= 238 1
= 1 3287
= 3287 1
= 7662 208
add0 127
law 8476
refl 3372
law 8478
subst 8475 3371 127 8477 8479
addS 127 0
law 8481
subst 8474 3372 261 8480 8482
refl 3367
law 8484
subst 8473 3367 261 8483 8485
subst 8472 3367 3339 3630 8486
refl 8469
law 8488
subst 8471 261 3339 8487 8489
* 1 238
= 8119 8491
= 8118 1
+ 64 8107
+ 8494 17
+ 8128 8132
+ 8496 1
+ 8128 8161
= 8497 8498
spec 8258 8107 8259
spec 8499 17 8500
= 8118 3363
= 8117 1
* 1 8171
* 5 25
+ 8128 59
= 8505 8506
spec 73 5 7534
spec 8507 8106 8508
= 8117 59
= 8100 1
= 8100 42
= 7975 7967
spec 66 127 1361
spec 8513 17 8514
refl 824
law 8516
subst 8512 742 8106 8515 8517
subst 8511 8178 8171 8187 8518
refl 827
law 8520
subst 8510 824 8171 8519 8521
subst 8503 8504 8494 8509 8522
refl 828
law 8524
subst 8502 827 8494 8523 8525
subst 8493 8495 8266 8501 8526
refl 829
law 8528
subst 8492 828 8266 8527 8529
subst 8264 8469 8267 8490 8530
subst 8264 8267 8126 8468 8531
refl 830
law 8533
subst 8263 829 8126 8532 8534
subst 8122 8127 8116 8262 8535
subst 8121 830 8116 8536 8534
+ 8110 8171
+ 8107 8538
+ 8105 8539
+ 64 8540
+ 17 8541
+ 17 8131
+ 8135 8543
+ 8132 8544
+ 8130 8545
+ 8128 8546
+ 127 8547
= 8548 1
+ 17 8540
+ 64 8550
+ 127 8546
+ 8128 8552
= 8553 8147
= 8552 1
+ 17 8539
+ 8105 8556
+ 127 8545
+ 8130 8558
= 8559 8154
= 8558 1
+ 17 8538
+ 8107 8562
+ 127 8544
+ 8132 8564
= 8565 8161
= 8564 1
+ 8110 8172
+ 127 8543
+ 8135 8569
= 8570 8168
refl 8568
law 8572
subst 8571 8172 8112 8177 8573
+ 127 8168
+ 8135 128
= 8575 8576
spec 3283 8110 3284
spec 8577 8171 8578
subst 8567 8568 8113 8574 8579
refl 8563
law 8581
subst 8566 8562 8113 8580 8582
+ 127 8161
+ 8132 128
= 8584 8585
spec 3283 8107 3284
spec 8586 8538 8587
subst 8561 8563 8114 8583 8588
refl 8557
law 8590
subst 8560 8556 8114 8589 8591
+ 127 8154
+ 8130 128
= 8593 8594
spec 3283 8105 3284
spec 8595 8539 8596
subst 8555 8557 8115 8592 8597
refl 8551
law 8599
subst 8554 8550 8115 8598 8600
+ 127 8147
+ 8128 128
= 8602 8603
spec 3283 64 3284
spec 8604 8540 8605
subst 8549 8551 8116 8601 8606
= 8102 128
= 8101 1
* 1 127
+ 1 8610
+ 51 8611
* 8612 8171
* 5 142
+ 5 8614
+ 51 8615
* 8616 8543
= 8617 1
+ 8105 8291
+ 64 8619
+ 8171 8620
+ 8130 8293
+ 8128 8622
+ 8543 8623
= 8624 1
+ 8110 8106
+ 8107 8626
+ 8105 8627
+ 64 8628
+ 5 8629
+ 8135 8131
+ 8132 8631
+ 8130 8632
+ 8128 8633
+ 17 8634
= 8635 1
+ 5 8628
+ 64 8637
+ 17 8633
+ 8128 8639
= 8640 8147
= 8639 1
+ 5 8627
+ 8105 8643
+ 17 8632
+ 8130 8645
= 8646 8154
= 8645 1
+ 5 8626
+ 8107 8649
+ 17 8631
+ 8132 8651
= 8652 8161
+ 17 8168
+ 8135 25
= 8654 8655
spec 7731 8110 7732
spec 8656 8106 8657
refl 8650
law 8659
subst 8653 8649 8538 8658 8660
+ 17 8161
+ 8132 25
= 8662 8663
spec 7731 8107 7732
spec 8664 8626 8665
subst 8648 8650 8539 8661 8666
refl 8644
law 8668
subst 8647 8643 8539 8667 8669
+ 17 8154
+ 8130 25
= 8671 8672
spec 7731 8105 7732
spec 8673 8627 8674
subst 8642 8644 8540 8670 8675
refl 8638
law 8677
subst 8641 8637 8540 8676 8678
+ 17 8147
+ 8128 25
= 8680 8681
spec 7731 64 7732
spec 8682 8628 8683
subst 8636 8638 8541 8679 8684
+ 8106 8620
+ 5 8686
+ 8131 8623
+ 17 8688
= 8689 25
= 8688 1
+ 8106 8619
+ 64 8692
+ 8131 8622
+ 8128 8694
= 8695 8147
= 8694 1
+ 8106 8291
+ 8105 8698
+ 8131 8293
+ 8130 8700
= 8701 8154
= 8700 1
+ 8106 8110
+ 8107 8704
+ 8131 8135
+ 8132 8706
= 8707 8161
spec 8185 8110 8186
refl 8705
law 8710
subst 8708 8704 8626 8709 8711
+ 8131 8161
+ 8132 8183
= 8713 8714
+ 7308 8
+ 7308 1
+ 5 8717
= 8716 8718
all 8719
spec 34 8106 1361
spec 8720 8107 8721
spec 8715 8110 8722
subst 8703 8705 8627 8712 8723
refl 8699
law 8725
subst 8702 8698 8627 8724 8726
+ 8131 8154
+ 8130 8183
= 8728 8729
spec 8720 8105 8721
spec 8730 8291 8731
subst 8697 8699 8628 8727 8732
refl 8693
law 8734
subst 8696 8692 8628 8733 8735
+ 8131 8147
+ 8128 8183
= 8737 8738
spec 8720 64 8721
spec 8739 8619 8740
subst 8691 8693 8629 8736 8741
refl 8687
law 8743
subst 8690 8686 8629 8742 8744
+ 8543 1
+ 17 8183
= 8746 8747
spec 7386 8106 7387
spec 8748 8620 8749
subst 8625 8687 8630 8745 8750
subst 8625 8630 8541 8685 8751
* 51 8171
* 8611 8171
+ 8753 8754
* 51 8543
* 8615 8543
+ 8756 8757
= 8758 1
+ 8171 8754
+ 8543 8757
= 8761 8746
= 8757 1
+ 8105 8110
+ 8494 8764
+ 8130 8135
+ 8496 8766
= 8767 1
+ 8107 8764
+ 64 8769
+ 8132 8766
+ 8128 8771
= 8772 8147
+ 8132 8154
+ 8130 8161
= 8774 8775
+ 8222 1
+ 5 8777
= 8225 8778
all 8779
spec 34 8107 1361
spec 8780 8105 8781
spec 8776 8110 8782
refl 8770
law 8784
subst 8773 8769 8619 8783 8785
spec 8499 8764 8500
subst 8768 8770 8620 8786 8787
* 8610 8171
+ 8504 8789
* 5 8543
* 8614 8543
+ 8791 8792
= 8793 1
+ 8494 8789
+ 8496 8792
= 8796 8497
= 8792 1
* 8610 5
* 8610 8106
+ 8799 8800
* 8614 17
* 8614 8131
+ 8802 8803
= 8804 1
+ 8105 8800
+ 8130 8803
= 8807 8154
= 8803 1
* 127 8106
* 1 8810
* 142 8131
* 5 8812
= 8813 59
= 8812 1
* 742 127
* 8099 142
= 8817 7967
refl 8816
law 8819
subst 8818 742 8106 8515 8820
= 1 8817
* 8099 1
* 142 686
= 8823 8824
all 7989
spec 86 127 1361
spec 8826 17 8827
spec 8825 127 8828
subst 8822 8816 8810 8829 8820
subst 8815 8816 8346 8821 8830
subst 8815 8346 8109 8360 8831
refl 8811
law 8833
subst 8814 8810 8109 8832 8834
* 8614 1
* 5 7975
= 8836 8837
spec 85 127 7972
spec 8838 8106 8839
subst 8809 8811 8110 8835 8840
refl 8806
law 8842
subst 8808 8800 8110 8841 8843
+ 1 8803
= 8804 8845
= 8802 1
* 1 163
* 5 161
= 8849 59
spec 8513 5 8514
refl 8848
law 8852
subst 8850 163 8104 8851 8853
spec 8838 5 8839
subst 8847 8848 8105 8854 8855
refl 8801
law 8857
subst 8846 8799 8105 8856 8858
subst 8805 8806 8764 8844 8859
* 8614 25
+ 8802 8836
= 8861 8862
* 17 240
* 8864 8
* 8864 5
* 8864 1
+ 8866 8867
= 8865 8868
all 8869
spec 74 8610 1361
spec 8870 5 8871
spec 8863 8106 8872
subst 8798 8801 8764 8860 8873
refl 8795
law 8875
subst 8797 8789 8764 8874 8876
+ 1 8792
= 8793 8878
refl 8790
law 8880
subst 8879 8504 8494 8509 8881
subst 8794 8795 8765 8877 8882
* 8615 1
+ 59 8836
= 8884 8885
spec 79 8610 7560
spec 8886 8171 8887
subst 8763 8790 8765 8883 8888
subst 8763 8765 8620 8788 8889
refl 8760
law 8891
subst 8762 8754 8620 8890 8892
+ 1 8757
= 8758 8894
= 8756 1
* 51 8106
+ 357 8897
* 51 8131
+ 4416 8899
= 8900 1
+ 5 8897
+ 17 8899
= 8903 25
spec 56 8106 1361
refl 8902
law 8906
subst 8904 8897 8106 8905 8907
+ 1 8899
= 8900 8909
spec 56 5 1361
refl 8898
law 8912
subst 8910 357 5 8911 8913
subst 8901 8902 8171 8908 8914
* 51 25
+ 4416 55
= 8916 8917
* 51 8
+ 357 55
= 8919 8920
all 8921
spec 74 51 1361
spec 8922 5 8923
spec 8918 8106 8924
subst 8896 8898 8171 8915 8925
refl 8755
law 8927
subst 8895 8753 8171 8926 8928
subst 8759 8760 8621 8893 8929
* 8616 1
+ 55 8884
= 8931 8932
spec 7650 8611 7651
spec 8933 8171 8934
subst 8618 8755 8621 8930 8935
subst 8618 8621 8541 8752 8936
* 8612 824
* 8616 8100
= 8939 8931
refl 8938
law 8941
subst 8940 824 8171 8519 8942
* 1 8100
= 8101 8944
= 951 1
+ 8611 51
+ 8615 51
= 8948 1
+ 51 8610
+ 1 8950
+ 5 356
+ 51 8
= 8952 8953
spec 34 1 1361
spec 33 51 8955
spec 8954 8610 8956
+ 8610 51
+ 1 8958
+ 8614 51
+ 5 8960
= 8961 8
+ 8614 1
+ 1 8614
= 8963 8964
spec 15 8610 1361
spec 8965 51 8966
refl 8959
law 8968
subst 8962 8958 8950 8967 8969
+ 8615 1
+ 5 8963
= 8971 8972
spec 22 8610 7429
spec 8973 51 8974
subst 8949 8959 8951 8970 8975
subst 8949 8951 8612 8957 8976
s 8611
= 1 8948
+ 8611 0
s 8980
+ 8615 0
s 8982
= 8983 208
add0 8611
law 8985
refl 8981
law 8987
subst 8984 8980 8611 8986 8988
addS 8611 0
law 8990
subst 8949 8981 8978 8989 8991
refl 8947
law 8993
subst 8979 8947 8978 8992 8994
= 951 208
= 246 1
* 3339 1
* 3275 5
= 8999 1
+ 55 686
+ 357 2195
= 9002 1
+ 1 686
+ 5 2195
= 9005 8
spec 8513 1 8514
refl 9004
law 9008
subst 9006 686 8610 9007 9009
+ 1 2195
= 9002 9011
refl 9001
law 9013
subst 9012 55 1 8034 9014
subst 9003 9004 8611 9010 9015
* 3275 1
+ 55 7975
= 9017 9018
spec 7650 127 7651
spec 9019 1 9020
subst 9000 9001 8611 9016 9021
= 246 64
refl 266
law 9024
subst 9023 261 3339 8487 9025
subst 8997 8998 8611 9022 9026
refl 823
law 9028
subst 8996 266 8611 9027 9029
subst 8946 8978 8947 8995 9030
subst 8946 8947 8612 8977 9031
refl 825
law 9033
subst 8945 823 8612 9032 9034
subst 8609 8938 8613 8943 9035
subst 8609 8613 8541 8937 9036
refl 826
law 9038
subst 8608 825 8541 9037 9039
subst 8103 8542 8116 8607 9040
subst 8103 8116 830 8537 9041
gen 9042
gen 9043
gen 9044
gen 9045
mp 835 8098 9046
intro 9047
imp 804 6836
all 9049
imp 9050 89
all 9051
imp 9052 89
imp 219 9053
all 9054
spec 9054 1 1361
spec 107 1 1361
mp 107 9056 9057
intro 9058
imp 278 6836
all 9060
imp 9061 89
all 9062
imp 9063 89
imp 234 9064
imp 9054 9065
all 9066
= 7 0
imp 9068 89
all 9069
imp 9070 89
imp 9071 813
all 9072
imp 9073 89
all 9074
imp 9075 89
imp 112 9076
ind 9054
* 6 127
s 9079
* 9080 1
* 294 0
s 9082
= 9081 9083
imp 9084 89
all 9085
imp 9086 89
imp 9071 9087
all 9088
spec 9074 0 1361
spec 196 1 1361
imp 112 201
imp 375 9092
spec 3540 0 3541
spec 9093 1 9094
mp 9071 9095 1361
mp 112 9096 2209
mp 195 9091 9097
intro 9098
dne 9099
intro 9100
gen 9101
mp 9089 9090 9102
intro 9103
intro 9104
mp 9077 9078 9105
spec 6769 5 6770
mp 117 9107 3517
mp 234 9108 1361
mp 219 1361 9109
= 7 238
imp 9111 89
all 9112
imp 9113 89
* 6250 17
s 9115
= 6846 9116
imp 9117 89
all 9118
imp 9119 89
imp 9114 9120
all 9121
imp 9122 89
all 9123
imp 9124 89
* 769 5
= 9126 7047
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
= 128 127
imp 9133 89
all 9134
imp 9135 89
* 875 5
= 9137 7059
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 6827 9144
imp 3432 9145
imp 6248 9146
imp 6245 9147
imp 5791 380
imp 677 9149
all 9150
* 970 5
s 7085
= 9152 9153
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 234 9160
imp 6375 9161
imp 9151 9162
imp 6294 9163
all 9164
= 356 376
imp 9166 89
all 9167
imp 9168 89
imp 757 495
imp 677 9170
all 9171
* 1002 5
* 5500 1
s 9174
= 9173 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 234 9182
imp 764 9183
imp 9172 9184
imp 9169 9185
all 9186
all 9187
spec 785 127 1361
spec 9188 17 9189
spec 9165 17 9190
spec 9148 5 9191
mp 753 9192 1361
mp 760 9193 1361
spec 107 17 1361
mp 9136 9194 9195
mp 1023 9196 1361
= 7 241
imp 9198 89
all 9199
imp 9200 89
* 7190 17
s 9202
= 7222 9203
imp 9204 89
all 9205
imp 9206 89
imp 9201 9207
all 9208
imp 9209 89
all 9210
imp 9211 89
= 7 486
imp 9213 89
all 9214
imp 9215 89
* 6518 1
* 6549 17
s 9218
= 9217 9219
imp 9220 89
all 9221
imp 9222 89
imp 9216 9223
all 9224
imp 9225 89
all 9226
imp 9227 89
* 142 9203
+ 9229 17
* 7190 9230
s 9231
= 7222 9232
imp 9233 89
all 9234
imp 9235 89
imp 9201 9236
all 9237
* 17 7047
+ 9239 1
spec 9226 9240 1361
* 1002 1
= 9242 5
imp 9243 89
all 9244
imp 9245 89
s 7298
* 6900 9247
* 127 9247
+ 9249 5
* 6250 9250
s 9251
= 1 9232
* 7190 1
s 9254
* 142 9255
+ 9256 1
* 7190 9257
s 9258
* 7192 9255
= 9259 9260
* 6549 1
s 9262
* 5 9263
+ 9264 1
* 6549 9265
s 9266
* 6549 5
s 9268
* 9269 9263
= 9267 9270
all 9271
spec 796 6250 1361
spec 9272 127 9273
spec 9261 5 9274
refl 9252
law 9276
subst 9253 9252 9248 9275 9277
= 1 142
imp 9279 89
* 7192 9203
= 7222 9281
imp 9282 89
all 9283
imp 9284 89
* 6549 240
s 9286
= 9242 9287
imp 9288 89
all 9289
imp 9290 89
* 9287 5
= 9242 9292
imp 9293 89
all 9294
imp 9295 89
imp 9291 9296
= 7142 17
imp 9298 89
all 9299
imp 9300 89
= 7142 69
imp 9302 89
all 9303
imp 9304 89
imp 9301 9305
all 9306
* 208 485
s 9308
spec 697 9309 1361
spec 9307 6900 9310
spec 9297 9247 9311
= 7 240
imp 9313 89
all 9314
imp 9315 89
= 9217 9287
imp 9317 89
all 9318
imp 9319 89
imp 7219 9320
spec 9321 1 1361
spec 225 1 1361
spec 224 142 9323
spec 700 1 1361
spec 699 142 9325
mp 9201 9326 1361
mp 5646 9324 9327
mp 9280 9328 1361
mp 9316 9322 9329
mp 7226 9312 9330
mp 9285 1361 9331
intro 9332
* 6549 127
s 9334
* 9287 9335
= 9217 9336
imp 9337 89
all 9338
imp 9339 89
subst 1138 1 142 1361 1849
* 486 491
s 9342
* 9343 1
= 9344 5
imp 9345 89
all 9346
imp 9347 89
* 9247 6900
= 1 9281
* 7192 1
* 1 7192
= 9351 9352
spec 66 6900 1361
spec 9353 9247 9354
refl 9248
law 9356
subst 9350 9248 9349 9355 9357
* 5470 1
= 9359 9203
imp 9360 89
all 9361
imp 9362 89
= 9344 9335
imp 9364 89
all 9365
imp 9366 89
* 9335 5
= 9344 9368
imp 9369 89
all 9370
imp 9371 89
imp 9367 9372
* 1100 540
s 9374
* 9375 1
= 9376 17
imp 9377 89
all 9378
imp 9379 89
= 9376 69
imp 9381 89
all 9382
imp 9383 89
imp 9380 9384
all 9385
spec 697 5441 1361
spec 9386 9247 9387
spec 9373 6900 9388
* 5441 17
= 9390 9247
spec 9361 17 1361
mp 9391 9392 1361
intro 9393
mp 9363 9389 9394
subst 9348 9349 9248 9358 9395
subst 9340 142 1 9341 9396
mp 9285 1361 9397
intro 9398
mp 9280 9333 9399
intro 9400
dne 9401
subst 9246 9248 9252 9278 9402
intro 9403
gen 9404
mp 9238 9241 9405
intro 9406
mp 9228 1361 9407
intro 9408
gen 9409
mp 9129 1361 9410
intro 9411
dne 9412
mp 9212 1361 9413
intro 9414
gen 9415
mp 9132 9197 9416
intro 9417
dne 9418
mp 9125 1361 9419
intro 9420
gen 9421
mp 9052 9110 9422
intro 9423
dne 9424
intro 9425
intro 9426
gen 9427
mp 9067 9106 9428
mp 9055 9059 9429
intro 9430
intro 9431
gen 9432
gen 9433
mp 822 9048 9434
intro 9435
s 163
* 17 9437
+ 9438 5
* 127 9439
s 9440
= 9441 1
* 17 17
* 5 9443
* 1 9444
* 1 17
+ 9446 8128
+ 9445 9447
+ 51 9448
s 742
* 9450 9437
= 1 9451
= 9451 1
+ 51 8128
+ 51 9446
* 9454 9455
+ 51 8106
+ 51 8104
* 9457 9458
= 9459 1
+ 9445 8128
+ 9455 9461
* 5 8109
+ 9463 8106
+ 9458 9464
= 9465 1
+ 9446 9461
+ 51 9467
+ 8104 9464
+ 51 9469
= 9470 356
+ 9463 1
+ 8104 9472
+ 8104 1
+ 9463 9474
= 9473 9475
+ 8129 8
+ 8129 1
+ 5 9478
= 9477 9479
all 9480
spec 34 9446 1361
spec 9481 9445 9482
spec 9476 8128 9483
refl 9468
law 9485
subst 9471 9467 9448 9484 9486
+ 9458 1
+ 51 9474
= 9488 9489
+ 7646 1
= 9491 8953
all 9492
spec 23 51 1361
spec 9493 9446 9494
spec 9490 9461 9495
subst 9466 9468 9449 9487 9496
* 51 9455
* 8128 9455
+ 9498 9499
* 51 9458
* 8106 9458
+ 9501 9502
= 9503 1
+ 9455 9499
+ 9458 9502
= 9506 9488
= 9502 1
+ 8128 9445
+ 8106 1
+ 1 8106
= 9510 9511
spec 15 8128 1361
spec 9512 9445 9513
* 8128 9446
+ 8418 9515
* 8106 51
* 8106 8104
+ 9517 9518
= 9519 1
+ 8128 9515
+ 8106 9518
= 9522 9510
= 9518 1
* 1 9443
* 5 9525
* 5 8108
* 17 9527
= 9528 1
* 64 9443
spec 8427 9443 8428
* 59 9443
* 69 8108
* 1 8108
= 9533 9534
= 70 9446
spec 66 5 1361
spec 9536 1 9537
refl 9532
law 9539
subst 9535 59 64 9538 9540
= 1 9533
* 163 1
* 127 59
= 9543 9544
all 9545
spec 86 5 1361
spec 9546 1 9547
spec 84 9443 9548
subst 9542 9532 9526 9549 9540
subst 9529 9532 9530 9541 9550
subst 9529 9530 9445 9531 9551
* 17 9446
* 5 9553
* 127 8104
* 17 9555
= 9556 70
= 9555 1
* 9446 17
* 8104 1
* 5 686
= 9560 9561
spec 85 17 7972
spec 9562 17 9563
* 70 17
* 163 127
= 9566 8610
= 686 8610
spec 66 17 1361
spec 9568 1 9569
refl 9565
law 9571
subst 9567 70 9446 9570 9572
= 1 9566
spec 8357 1 8358
spec 9545 17 9575
subst 9574 9565 9553 9576 9572
subst 9558 9565 9559 9573 9577
subst 9558 9559 9525 9564 9578
refl 9554
law 9580
subst 9557 9553 9525 9579 9581
* 17 686
= 8445 9583
spec 9546 17 9547
spec 9584 9446 9585
subst 9524 9554 9526 9582 9586
subst 9524 9526 9445 9552 9587
refl 9521
law 9589
subst 9523 9515 9445 9588 9590
+ 1 9518
= 9519 9592
spec 53 8128 1361
refl 9516
law 9595
subst 9593 8418 8128 9594 9596
subst 9520 9521 9509 9591 9597
* 8106 356
+ 9517 8445
= 9599 9600
* 8131 8
* 8131 5
+ 9603 8351
= 9602 9604
all 9605
spec 74 8128 1361
spec 9606 51 9607
spec 9601 9446 9608
subst 9508 9516 9509 9598 9609
subst 9508 9509 9461 9514 9610
refl 9505
law 9612
subst 9507 9499 9461 9611 9613
+ 1 9502
= 9503 9615
= 9501 1
* 51 51
* 51 9446
+ 9618 9619
* 51 8104
+ 9618 9621
= 9622 1
+ 51 9619
+ 51 9621
= 9625 356
spec 56 9446 1361
refl 9624
law 9628
subst 9626 9619 9446 9627 9629
+ 1 9621
= 9622 9631
spec 56 51 1361
refl 9620
law 9634
subst 9632 9618 51 9633 9635
subst 9623 9624 9455 9630 9636
* 51 356
+ 9618 55
= 9638 9639
spec 8922 51 8923
spec 9640 9446 9641
subst 9617 9620 9455 9637 9642
refl 9500
law 9644
subst 9616 9498 9455 9643 9645
subst 9504 9505 9462 9614 9646
* 9457 1
+ 55 8445
= 9648 9649
spec 7650 8128 7651
spec 9650 9455 9651
subst 9460 9500 9462 9647 9652
subst 9460 9462 9449 9497 9653
* 9454 787
* 9457 9437
= 9656 9648
= 9437 1
+ 9446 51
+ 1 8104
= 9474 9660
spec 15 9446 1361
spec 9661 51 9662
s 9446
+ 8104 51
= 1 9665
= 9665 1
+ 9446 0
s 9668
+ 8104 0
s 9670
= 9671 208
add0 9446
law 9673
refl 9669
law 9675
subst 9672 9668 9446 9674 9676
addS 9446 0
law 9678
subst 9667 9669 9664 9677 9679
refl 9659
law 9681
subst 9666 9659 9664 9680 9682
= 9437 208
refl 787
law 9685
subst 9684 70 9446 9570 9686
subst 9658 9664 9659 9683 9687
subst 9658 9659 9455 9663 9688
refl 9655
law 9690
subst 9657 787 9455 9689 9691
* 1 9437
= 9451 9693
= 9450 1
+ 8128 51
spec 9512 51 9513
s 8128
+ 8106 51
= 1 9699
= 9699 1
+ 8128 0
s 9702
+ 8106 0
s 9704
= 9705 208
add0 8128
law 9707
refl 9703
law 9709
subst 9706 9702 8128 9708 9710
addS 8128 0
law 9712
subst 9701 9703 9698 9711 9713
refl 9696
law 9715
subst 9700 9696 9698 9714 9716
= 9450 208
spec 9568 5 9569
refl 792
law 9720
subst 9718 69 8128 9719 9721
subst 9695 9698 9696 9717 9722
subst 9695 9696 9454 9697 9723
refl 793
law 9725
subst 9694 792 9454 9724 9726
subst 9453 9655 9456 9692 9727
subst 9453 9456 9449 9654 9728
subst 9452 793 9449 9729 9726
+ 9448 51
+ 8104 8106
+ 9463 9732
+ 9733 51
= 9734 1
+ 51 9447
+ 9445 9736
+ 9463 356
+ 51 9472
= 9738 9739
* 17 8134
+ 9741 8
+ 9741 1
+ 5 9743
= 9742 9744
all 9745
spec 34 9445 1361
spec 9746 51 9747
spec 9740 9447 9748
+ 9447 51
+ 9445 9750
+ 9732 51
+ 9463 9752
= 9753 9472
= 9752 1
+ 9446 9454
+ 8104 356
= 9757 9489
spec 9481 51 9482
spec 9758 8128 9759
+ 9446 9696
+ 8104 9699
= 9762 9474
refl 9761
law 9764
subst 9763 9696 9454 9697 9765
+ 9732 1
+ 8104 9510
= 9767 9768
+ 8129 5
+ 9770 1
= 9771 9477
all 9772
spec 23 9446 1361
spec 9773 8128 9774
spec 9769 51 9775
subst 9755 9761 9756 9766 9776
subst 9755 9756 9736 9760 9777
refl 9751
law 9779
subst 9754 9750 9736 9778 9780
+ 9733 1
+ 9463 9767
= 9782 9783
+ 9741 5
+ 9785 1
= 9786 9742
all 9787
spec 23 9445 1361
spec 9788 9447 9789
spec 9784 51 9790
subst 9735 9751 9737 9781 9791
subst 9735 9737 9449 9749 9792
s 9448
= 1 9734
+ 9448 0
s 9796
+ 9733 0
s 9798
= 9799 208
add0 9448
law 9801
refl 9797
law 9803
subst 9800 9796 9448 9802 9804
addS 9448 0
law 9806
subst 9735 9797 9794 9805 9807
refl 9731
law 9809
subst 9795 9731 9794 9808 9810
= 9441 208
= 9440 1
* 1 8128
+ 9814 5
+ 1 9815
* 17 9816
* 5 8106
+ 9818 17
+ 5 9819
* 127 9820
= 9821 1
* 17 9815
+ 70 9823
* 127 9819
+ 163 9825
= 9826 1
+ 9446 9823
+ 8104 9825
= 9829 9474
= 9825 1
* 17 9814
+ 9832 69
* 127 9818
+ 9834 742
= 9835 1
+ 9445 69
+ 9463 742
= 9838 9472
refl 9837
law 9840
subst 9839 69 8128 9719 9841
+ 1 742
= 9835 9843
= 9834 1
* 17 8128
* 1 9846
* 5 8810
= 9848 59
= 8810 1
* 8128 17
spec 9584 17 9585
* 69 17
= 8816 8610
refl 9853
law 9855
subst 9854 69 8128 9719 9856
= 1 8816
* 742 1
* 127 70
= 9859 9860
spec 8357 5 8358
spec 9861 17 9862
subst 9858 9853 9846 9863 9856
subst 9850 9853 9851 9857 9864
subst 9850 9851 9444 9852 9865
refl 9847
law 9867
subst 9849 9846 9444 9866 9868
* 9446 8128
spec 9562 8128 9563
* 70 8128
* 163 8106
= 9873 8107
refl 9872
law 9875
subst 9874 70 9446 9570 9876
= 1 9873
spec 9545 8128 9575
subst 9878 9872 9832 9879 9876
subst 9845 9872 9870 9877 9880
subst 9845 9870 9847 9871 9881
subst 9845 9847 9445 9869 9882
refl 9833
law 9884
subst 9844 9832 9445 9883 9885
subst 9836 9837 9461 9842 9886
+ 9818 1
* 127 9888
+ 9834 686
= 9889 9890
spec 8324 9814 8325
spec 9891 5 9892
subst 9831 9833 9461 9887 9893
refl 9828
law 9895
subst 9830 9823 9461 9894 9896
+ 1 9825
= 9826 9898
refl 9824
law 9900
subst 9899 70 9446 9570 9901
subst 9827 9828 9467 9897 9902
spec 8324 1 8325
spec 7496 9815 9904
subst 9822 9824 9467 9903 9905
subst 9822 9467 9448 9484 9906
= 9440 686
= 9439 1
+ 9815 1
+ 9819 5
= 9911 1
+ 9814 13
+ 9818 8
+ 5 9888
= 9914 9915
* 17 8131
+ 9917 8
+ 9917 1
+ 5 9919
= 9918 9920
all 9921
spec 34 9814 1361
spec 9922 1 9923
spec 9916 5 9924
+ 9814 8
+ 9818 18
= 9927 9888
refl 9926
law 9929
subst 9928 8 13 7689 9930
+ 9819 1
+ 9818 25
= 9932 9933
+ 9917 5
+ 9935 1
= 9936 9918
all 9937
spec 23 9814 1361
spec 9938 5 9939
spec 9934 1 9940
subst 9912 9926 9913 9931 9941
subst 9912 9913 9816 9925 9942
= 9439 13
= 9438 1
* 5 9455
* 17 9458
= 9947 1
+ 5 9814
spec 6805 9814 6806
* 5 9446
+ 7480 9951
* 17 8104
+ 7483 9953
= 9954 1
+ 5 9951
+ 17 9953
= 9957 25
= 9953 1
* 64 17
spec 8427 17 8428
* 59 17
* 69 127
= 9963 8610
refl 9962
law 9965
subst 9964 59 64 9538 9966
= 1 9963
spec 84 17 9548
subst 9968 9962 9951 9969 9966
subst 9959 9962 9960 9967 9970
subst 9959 9960 9814 9961 9971
refl 9956
law 9973
subst 9958 9951 9814 9972 9974
+ 1 9953
= 9954 9976
refl 9952
law 9978
subst 9977 7480 5 7506 9979
subst 9955 9956 9949 9975 9980
spec 7513 9446 7514
subst 9948 9952 9949 9981 9982
subst 9948 9949 9815 9950 9983
= 9438 70
refl 788
law 9986
subst 9985 787 9455 9689 9987
subst 9945 9946 9815 9984 9988
refl 789
law 9990
subst 9944 788 9815 9989 9991
subst 9909 9910 9816 9943 9992
refl 790
law 9994
subst 9908 789 9816 9993 9995
subst 9813 9817 9448 9907 9996
refl 791
law 9998
subst 9812 790 9448 9997 9999
subst 9442 9794 9731 9811 10000
subst 9442 9731 9449 9793 10001
subst 9442 9449 793 9730 10002
gen 10003
gen 10004
gen 10005
mp 797 9436 10006
intro 10007
* 4532 5
* 5441 1
s 10010
= 10009 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
= 58 240
imp 10019 89
all 10020
spec 6247 208 1361
spec 460 1 1361
mp 460 10022 10023
= 128 142
imp 10025 89
all 10026
imp 10027 89
imp 921 201
imp 6086 10029
spec 3540 17 3541
spec 10030 127 10031
+ 208 5
= 10033 17
spec 802 5 1361
+ 6 17
= 10036 1
+ 51 13
+ 183 5
= 1 10039
= 10039 1
+ 3337 5
= 10042 1
+ 51 18
= 10044 356
refl 8953
law 10046
subst 10045 8 13 7689 10047
+ 3337 1
+ 51 25
= 10049 10050
spec 9493 5 9494
spec 10051 1 10052
subst 10043 8953 10038 10048 10053
= 10039 13
= 183 1
+ 5 51
spec 6805 51 6806
= 1 3362
= 3362 1
s 2890
= 3370 208
refl 10061
law 10063
subst 10062 2890 5 2896 10064
addS 5 0
law 10066
subst 10060 10061 6 10065 10067
refl 10057
law 10069
subst 10059 10057 6 10068 10070
subst 10056 10057 7646 10058 10071
refl 7
law 10073
subst 10055 6 7646 10072 10074
subst 10041 9491 10038 10054 10075
subst 10040 7 10038 10076 10074
+ 356 5
spec 9493 1 9494
spec 9492 5 10079
= 10036 42
+ 1 51
spec 15 1 1361
spec 14 51 10083
= 1 10057
= 10057 1
+ 1 0
s 10087
= 10061 208
add0 1
law 10090
refl 10088
law 10092
subst 10089 10087 1 10091 10093
addS 1 0
law 10095
subst 10086 10088 208 10094 10096
refl 10082
law 10098
subst 10085 10082 208 10097 10099
subst 3545 10082 356 10084 10100
refl 10033
law 10102
subst 10081 208 356 10101 10103
subst 10037 10078 10038 10080 10104
subst 10037 10038 7 10077 10105
subst 10037 7 17 1361 10106
mp 10034 10035 10107
intro 10108
mp 804 10032 10109
mp 10028 10110 1361
mp 6827 10024 10111
* 6396 5
s 9359
= 10113 10114
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
* 4532 1
* 4531 4531
* 4531 10123
s 10124
= 10122 10125
imp 10126 89
all 10127
= 356 4531
imp 10129 89
all 10130
imp 10131 89
spec 740 765 1361
= 356 246
imp 10134 89
all 10135
imp 10136 89
imp 677 10137
imp 6994 10138
spec 684 183 1361
spec 10139 240 10140
mp 6990 10141 7025
mp 6294 10142 1361
mp 10132 10133 10143
* 241 491
s 10145
* 10146 5
s 9344
= 10147 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
* 238 17
* 238 6395
* 10156 10157
+ 10158 5
* 6396 10159
= 10160 10114
imp 10161 89
all 10162
imp 10163 89
* 261 4531
* 1819 10165
+ 10166 1
spec 10153 10167 1361
* 4532 10167
* 5441 10166
s 10170
= 10169 10171
spec 10162 10166 1361
= 10160 1
* 4532 10166
+ 10175 10122
* 6396 10158
+ 10177 10113
= 10178 1
+ 10175 10125
* 6395 6395
* 6395 10181
s 10182
+ 10177 10183
= 10184 1
* 874 10166
s 10186
+ 10175 10187
* 5354 10158
s 10189
+ 10177 10190
= 10191 1
+ 4532 874
* 10193 10166
s 10194
+ 6396 5354
* 10196 10158
s 10197
* 1 10158
s 10199
= 10198 10200
= 1 5470
= 5470 1
+ 261 183
* 10204 485
s 10205
+ 238 261
* 10207 376
s 10208
= 10209 1
+ 4531 874
s 10211
= 1 10196
+ 6396 1
+ 6395 1
s 10215
= 10214 10216
spec 11 4531 1361
spec 10217 874 10218
refl 10193
law 10220
subst 10213 10193 10212 10219 10221
= 10209 208
* 10207 1
+ 249 266
= 10224 10225
+ 241 5
* 10227 1
* 241 1
+ 10229 59
= 10228 10230
all 10231
spec 80 261 1361
spec 10232 183 10233
spec 10226 485 10234
refl 10206
law 10236
subst 10223 10205 10211 10235 10237
subst 10210 10212 10193 10222 10238
* 1 376
s 10240
= 5470 10241
+ 261 17
s 10243
= 1 10207
addS 261 17
law 10246
refl 10204
law 10248
subst 10245 10204 10244 10247 10249
= 241 208
+ 238 127
= 1 10252
refl 10243
law 10254
subst 10253 10243 142 1361 10255
refl 238
law 10257
subst 10251 142 10243 10256 10258
subst 7658 10244 10204 10250 10259
refl 5441
law 10261
subst 10242 238 10204 10260 10262
subst 10203 10206 10193 10239 10263
subst 10202 5441 10193 10264 10262
refl 10195
law 10266
subst 10201 10193 5441 10265 10267
+ 10175 10186
s 10269
+ 10177 10189
s 10271
= 10272 208
= 1 10197
* 10196 1
* 6396 1
* 5354 1
+ 10276 10277
= 10275 10278
+ 10146 5
* 10280 1
* 10146 1
+ 10282 59
= 10281 10283
all 10284
spec 80 4532 1361
spec 10285 874 10286
spec 10279 10166 10287
refl 10194
law 10289
subst 10274 10194 10269 10288 10290
refl 10270
law 10292
subst 10273 10269 10194 10291 10293
addS 10175 10186
law 10295
subst 10192 10270 10195 10294 10296
subst 10192 10195 10171 10268 10297
+ 10177 208
= 10184 10299
= 1 10189
= 10189 1
* 183 1819
* 485 10165
* 10303 10304
* 376 10157
* 1 10306
= 10307 10182
* 261 10156
= 1 10309
= 10309 1
* 183 5
* 261 10312
* 261 17
* 238 10314
= 10315 249
refl 10313
law 10317
subst 10316 10312 485 1361 10318
+ 9818 8104
+ 8128 10320
+ 5 10321
= 1 10315
= 10315 1
+ 5 8128
* 3339 10325
* 3275 8111
= 10327 1
+ 10325 10320
+ 8111 1
+ 17 9510
= 10330 10331
spec 7386 8128 7387
spec 10332 10320 10333
* 51 10325
* 127 10325
+ 10335 10336
* 51 8111
* 142 8111
+ 10338 10339
= 10340 1
+ 10325 10336
+ 8111 10339
= 10343 10330
= 10339 1
+ 8104 9818
+ 1 8129
= 9478 10347
spec 15 8104 1361
spec 10348 9818 10349
* 127 8128
+ 163 10351
* 142 8106
+ 161 10353
= 10354 1
+ 8104 10351
+ 8129 10353
= 10357 9478
= 10353 1
* 5 742
* 17 8099
= 10361 70
refl 10360
law 10363
subst 10362 742 8106 8515 10364
* 8104 17
* 8129 1
* 17 7975
= 10367 10368
spec 9546 127 9547
spec 10369 17 10370
* 163 17
* 161 127
= 10373 8610
refl 10372
law 10375
subst 10374 163 8104 8851 10376
= 1 10373
* 161 1
* 142 70
= 10379 10380
spec 8826 5 8827
spec 10381 17 10382
subst 10378 10372 10351 10383 10376
subst 10359 10372 10366 10377 10384
subst 10359 10366 10360 10371 10385
subst 10359 10360 9818 10365 10386
refl 10356
law 10388
subst 10358 10351 9818 10387 10389
+ 1 10353
= 10354 10391
refl 10352
law 10393
subst 10392 163 8104 8851 10394
subst 10355 10356 10346 10390 10395
* 142 25
+ 161 7975
= 10397 10398
* 240 8
+ 7977 7643
= 10400 10401
all 10402
spec 74 127 1361
spec 10403 5 10404
spec 10399 8128 10405
subst 10345 10352 10346 10396 10406
subst 10345 10346 10320 10350 10407
refl 10342
law 10409
subst 10344 10336 10320 10408 10410
+ 1 10339
= 10340 10412
= 10338 1
* 51 8128
+ 357 10415
+ 4416 8897
= 10417 1
+ 5 10415
+ 17 8897
= 10420 25
spec 56 8128 1361
refl 10419
law 10423
subst 10421 10415 8128 10422 10424
+ 1 8897
= 10417 10426
refl 10416
law 10428
subst 10427 357 5 8911 10429
subst 10418 10419 10325 10425 10430
spec 8918 8128 8924
subst 10414 10416 10325 10431 10432
refl 10337
law 10434
subst 10413 10335 10325 10433 10435
subst 10341 10342 10329 10411 10436
spec 9019 10325 9020
subst 10328 10337 10329 10437 10438
subst 10328 10329 10322 10334 10439
* 3339 10312
* 3275 10314
= 10442 9017
= 10314 1
* 3337 5
* 3339 17
= 10446 1
+ 357 69
+ 4416 742
= 10449 1
+ 5 69
+ 17 742
= 10452 25
refl 10451
law 10454
subst 10453 69 8128 9719 10455
= 10449 9843
refl 10448
law 10458
subst 10457 357 5 8911 10459
subst 10450 10451 10325 10456 10460
= 8998 9001
spec 7650 17 7651
spec 10462 5 10463
subst 10447 10448 10325 10461 10464
= 10314 9446
refl 10312
law 10467
subst 10466 183 3337 3383 10468
subst 10444 10445 10325 10465 10469
refl 10441
law 10471
subst 10443 10312 10325 10470 10472
* 1 10314
= 10315 10474
subst 10475 261 3339 8487 10318
subst 10324 10441 10326 10473 10476
subst 10324 10326 10322 10440 10477
subst 10323 10313 10322 10478 10318
+ 5 8104
* 3337 10480
+ 17 8129
* 3339 10482
= 10483 1
+ 8128 9818
+ 10480 10485
+ 8106 9917
+ 10482 10487
= 10488 1
+ 8104 10485
+ 5 10490
+ 8129 10487
+ 17 10492
= 10493 25
= 10492 1
+ 8128 10346
+ 8129 9917
+ 8106 10497
= 10498 9510
refl 10496
law 10500
subst 10499 10346 10320 10350 10501
+ 8129 9510
+ 8106 9478
= 10503 10504
+ 8238 8
+ 8238 1
+ 5 10507
= 10506 10508
all 10509
spec 34 8104 1361
spec 10510 8128 10511
spec 10505 9818 10512
subst 10495 10496 10321 10502 10513
refl 10491
law 10515
subst 10494 10490 10321 10514 10516
+ 10482 1
+ 17 9478
= 10518 10519
spec 7386 8104 7387
spec 10520 10485 10521
subst 10489 10491 10322 10517 10522
* 51 10480
* 17 10480
+ 10524 10525
* 51 10482
* 127 10482
+ 10527 10528
= 10529 1
+ 10480 10525
+ 10482 10528
= 10532 10518
= 10528 1
+ 69 9953
* 127 8129
+ 742 10536
= 10537 1
+ 8128 9953
+ 8106 10536
= 10540 9510
= 10536 1
* 8128 127
spec 9584 127 9585
* 742 142
= 10545 7967
refl 9963
law 10547
subst 10546 69 8128 9719 10548
= 1 10545
spec 9861 127 9862
subst 10550 9963 9953 10551 10548
subst 10542 9963 10543 10549 10552
subst 10542 10543 9818 10544 10553
refl 10539
law 10555
subst 10541 9953 9818 10554 10556
+ 1 10536
= 10537 10558
refl 10535
law 10560
subst 10559 69 8128 9719 10561
subst 10538 10539 10485 10557 10562
* 127 25
+ 742 686
= 10564 10565
spec 8324 5 8325
spec 10566 8104 10567
subst 10534 10535 10485 10563 10568
refl 10531
law 10570
subst 10533 10525 10485 10569 10571
+ 1 10528
= 10529 10573
= 10527 1
+ 357 9621
* 51 8129
+ 4416 10577
= 10578 1
+ 5 9621
+ 17 10577
= 10581 25
spec 56 8104 1361
refl 10580
law 10584
subst 10582 9621 8104 10583 10585
+ 1 10577
= 10578 10587
refl 10576
law 10589
subst 10588 357 5 8911 10590
subst 10579 10580 10480 10586 10591
spec 8918 8104 8924
subst 10575 10576 10480 10592 10593
refl 10526
law 10595
subst 10574 10524 10480 10594 10596
subst 10530 10531 10486 10572 10597
spec 10462 10480 10463
subst 10484 10526 10486 10598 10599
subst 10484 10486 10322 10523 10600
* 3337 1819
* 3339 10156
= 10603 8998
= 10156 1
* 3339 5
* 3275 17
= 10607 1
+ 357 163
+ 4416 161
= 10610 1
+ 5 163
+ 17 161
= 10613 25
refl 10612
law 10615
subst 10614 163 8104 8851 10616
+ 1 161
= 10610 10618
refl 10609
law 10620
subst 10619 357 5 8911 10621
subst 10611 10612 10480 10617 10622
spec 9019 5 9020
subst 10608 10609 10480 10623 10624
= 10156 9446
refl 1819
law 10627
subst 10626 261 3339 8487 10628
subst 10605 10606 10480 10625 10629
refl 10602
law 10631
subst 10604 1819 10480 10630 10632
* 1 10156
= 10309 10634
refl 10303
law 10636
subst 10635 183 3337 3383 10637
subst 10311 10602 10481 10633 10638
subst 10311 10481 10322 10601 10639
subst 10311 10322 10313 10479 10640
subst 10311 10313 4531 10319 10641
subst 10310 10303 4531 10642 10637
* 6395 1
= 10644 10182
= 1 10306
= 10306 1
* 485 261
* 10648 4531
* 376 238
* 10650 6395
* 1 6395
= 10651 10652
* 376 1
= 10654 10240
spec 66 485 1361
spec 10655 261 10656
refl 10649
law 10658
subst 10653 10648 4531 10657 10659
= 1 10651
* 10650 1
* 376 249
= 10662 10663
* 491 5
* 10665 1
* 491 59
= 10666 10667
all 10668
spec 86 485 1361
spec 10669 261 10670
spec 10664 4531 10671
subst 10661 10649 10304 10672 10659
subst 10647 10649 10123 10660 10673
refl 10304
law 10675
subst 10646 10304 10123 10674 10676
refl 10124
law 10678
subst 10645 10123 10304 10677 10679
subst 10308 4531 10303 10643 10680
* 10156 1
* 5354 10682
* 10309 10654
= 10683 10684
* 5400 59
* 491 1
* 246 10687
= 10686 10688
all 10689
* 241 17
* 10691 59
* 557 70
= 10692 10693
all 10694
all 10695
spec 748 183 1361
spec 10696 485 10697
spec 10690 1819 10698
spec 10685 10165 10699
subst 10302 10305 10124 10681 10700
refl 10186
law 10702
subst 10301 10186 10124 10701 10703
refl 10180
law 10705
subst 10300 10124 10186 10704 10706
subst 10185 10188 10171 10298 10707
+ 10177 1
= 10178 10709
refl 10176
law 10711
subst 10710 10122 10125 1361 10712
subst 10179 10180 10171 10708 10713
+ 10158 1
* 6396 10715
+ 10177 10276
= 10716 10717
* 10146 8
+ 10147 10282
= 10719 10720
all 10721
spec 74 4532 1361
spec 10722 10166 10723
spec 10718 1 10724
subst 10174 10176 10171 10714 10725
mp 10172 10173 10726
intro 10727
mp 10164 10168 10728
intro 10729
mp 10155 1361 10730
intro 10731
gen 10732
mp 10128 10144 10733
intro 10734
dne 10735
mp 10121 1361 10736
intro 10737
gen 10738
mp 10021 10112 10739
intro 10740
dne 10741
mp 10018 1361 10742
intro 10743
gen 10744
mp 233 1361 10745
intro 10746
dne 10747
intro 10748
intro 10749
intro 10750
intro 10751
gen 10752
gen 10753
gen 10754
gen 10755
mp 786 10008 10756
intro 10757
* 8099 69
= 10759 1
* 127 83
* 127 69
* 142 10762
= 10763 1
* 127 8426
* 161 163
= 1 10766
spec 10381 70 10382
refl 744
law 10769
subst 10767 744 10765 10768 10770
= 10763 7975
= 10762 1
* 17 163
= 1 10774
= 10774 1
= 10774 70
refl 8426
law 10778
subst 10777 70 9446 9570 10779
subst 10776 9951 9814 9972 10780
subst 10775 8426 9814 10781 10779
* 17 64
= 10351 1
* 1 69
= 10360 59
refl 10785
law 10787
subst 10786 69 8128 9719 10788
* 9446 5
spec 9562 5 9563
* 70 5
= 10372 9446
refl 10792
law 10794
subst 10793 70 9446 9570 10795
= 1 10372
spec 9545 5 9575
subst 10797 10792 10783 10798 10795
subst 10784 10792 10790 10796 10799
subst 10784 10790 10785 10791 10800
subst 10784 10785 9814 10789 10801
= 10762 686
refl 83
law 10804
subst 10803 59 64 9538 10805
subst 10773 10783 9814 10802 10806
subst 10773 9814 8426 10782 10807
refl 10761
law 10809
subst 10772 83 8426 10808 10810
subst 10764 10765 744 10771 10811
spec 8825 59 8828
subst 10760 10761 744 10812 10813
gen 10814
gen 10815
gen 10816
gen 10817
mp 749 10758 10818
intro 10819
spec 731 1 1361
mp 677 10821 1361
* 183 1
* 17 9443
s 10824
= 10823 10825
imp 10826 89
all 10827
imp 10828 89
s 59
* 6 10830
= 10831 735
spec 10827 10830 1361
s 64
* 208 10834
* 1 1
* 1 10836
s 10837
= 10835 10838
subst 1757 5 208 1361 1759
* 6 5
s 10841
* 389 10842
= 10843 1
+ 10836 10837
+ 10836 10845
+ 10836 10846
+ 1 10847
+ 1 10848
+ 1 10849
+ 51 10850
+ 51 10851
* 208 208
* 208 10853
s 10854
* 6 6
* 6 10856
s 10857
= 1 10858
= 10858 1
+ 10851 51
+ 733 734
+ 733 10862
+ 733 10863
+ 5 10864
+ 5 10865
+ 5 10866
+ 51 10867
+ 10868 51
= 10869 1
+ 10850 51
+ 51 10871
+ 10867 51
+ 51 10873
= 10874 356
= 10873 1
+ 51 10849
+ 1 10877
spec 8954 10849 8956
+ 10849 51
+ 1 10880
+ 10866 51
+ 5 10882
= 10883 8
= 10882 1
+ 51 10848
+ 1 10886
spec 8954 10848 8956
+ 10848 51
+ 1 10889
+ 10865 51
+ 5 10891
= 10892 8
= 10891 1
+ 51 10847
+ 1 10895
spec 8954 10847 8956
+ 10847 51
+ 1 10898
+ 10864 51
+ 5 10900
= 10901 8
= 10900 1
+ 51 10846
+ 10836 10904
+ 733 356
+ 733 1
+ 51 10907
= 10906 10908
+ 9443 8
+ 9443 1
+ 5 10911
= 10910 10912
all 10913
spec 34 10836 1361
spec 10914 51 10915
spec 10909 10846 10916
+ 10846 51
+ 10836 10918
+ 10863 51
+ 733 10920
= 10921 10907
= 10920 1
+ 51 10845
+ 10836 10924
spec 10909 10845 10916
+ 10845 51
+ 10836 10927
+ 10862 51
+ 733 10929
= 10930 10907
= 10929 1
+ 51 10837
+ 10836 10933
spec 10909 10837 10916
+ 10837 51
+ 10836 10936
+ 734 51
+ 733 10938
= 10939 10907
+ 734 1
+ 1 734
= 10941 10942
spec 15 10837 1361
spec 10943 51 10944
refl 10937
law 10946
subst 10940 10936 10933 10945 10947
+ 10862 1
+ 733 10941
= 10949 10950
+ 9443 5
+ 10952 1
= 10953 10910
all 10954
spec 23 10836 1361
spec 10955 10837 10956
spec 10951 51 10957
subst 10932 10937 10934 10948 10958
subst 10932 10934 10924 10935 10959
refl 10928
law 10961
subst 10931 10927 10924 10960 10962
+ 10863 1
+ 733 10949
= 10964 10965
spec 10955 10845 10956
spec 10966 51 10967
subst 10923 10928 10925 10963 10968
subst 10923 10925 10904 10926 10969
refl 10919
law 10971
subst 10922 10918 10904 10970 10972
+ 10864 1
+ 733 10964
= 10974 10975
spec 10955 10846 10956
spec 10976 51 10977
subst 10903 10919 10905 10973 10978
subst 10903 10905 10895 10917 10979
refl 10899
law 10981
subst 10902 10898 10895 10980 10982
+ 10865 1
+ 5 10974
= 10984 10985
spec 22 10847 7429
spec 10986 51 10987
subst 10894 10899 10896 10983 10988
subst 10894 10896 10886 10897 10989
refl 10890
law 10991
subst 10893 10889 10886 10990 10992
+ 10866 1
+ 5 10984
= 10994 10995
spec 22 10848 7429
spec 10996 51 10997
subst 10885 10890 10887 10993 10998
subst 10885 10887 10877 10888 10999
refl 10881
law 11001
subst 10884 10880 10877 11000 11002
+ 10867 1
+ 5 10994
= 11004 11005
spec 22 10849 7429
spec 11006 51 11007
subst 10876 10881 10878 11003 11008
subst 10876 10878 10851 10879 11009
refl 10872
law 11011
subst 10875 10871 10851 11010 11012
+ 10868 1
+ 51 11004
= 11014 11015
spec 9493 10850 9494
spec 11016 51 11017
subst 10870 10872 10852 11013 11018
s 10851
= 1 10869
+ 10851 0
s 11022
+ 10868 0
s 11024
= 11025 208
add0 10851
law 11027
refl 11023
law 11029
subst 11026 11022 10851 11028 11030
addS 10851 0
law 11032
subst 10870 11023 11020 11031 11033
refl 10861
law 11035
subst 11021 10861 11020 11034 11036
= 10858 208
= 10857 1
+ 1 10836
+ 1 11040
+ 51 11041
* 356 11042
+ 5 733
+ 5 11044
+ 51 11045
* 7646 11046
= 11047 1
+ 1 10846
+ 11042 11049
+ 5 10863
+ 11046 11051
= 11052 1
+ 11041 11049
+ 51 11054
+ 11045 11051
+ 51 11056
= 11057 356
= 11056 1
+ 11040 11049
+ 1 11060
+ 11044 11051
+ 5 11062
= 11063 8
= 11062 1
+ 10836 11049
+ 1 11066
+ 733 11051
+ 5 11068
= 11069 8
+ 733 8
+ 5 10907
= 11071 11072
spec 10914 1 10915
spec 11073 10846 11074
refl 11067
law 11076
subst 11070 11066 10848 11075 11077
+ 11044 1
= 11079 11072
spec 22 10836 7429
spec 11080 11049 11081
subst 11065 11067 10849 11078 11082
refl 11061
law 11084
subst 11064 11060 10849 11083 11085
+ 11045 1
+ 5 11079
= 11087 11088
spec 22 11040 7429
spec 11089 11049 11090
subst 11059 11061 10850 11086 11091
refl 11055
law 11093
subst 11058 11054 10850 11092 11094
+ 11046 1
+ 51 11087
= 11096 11097
spec 9493 11041 9494
spec 11098 11049 11099
subst 11053 11055 10851 11095 11100
* 51 11042
* 1 11042
+ 11102 11103
* 51 11046
* 5 11046
+ 11105 11106
= 11107 1
+ 11042 11103
+ 11046 11106
= 11110 11096
= 11106 1
* 1 11041
+ 52 11113
* 5 11045
+ 7480 11115
= 11116 1
+ 1 11113
+ 5 11115
= 11119 8
= 11115 1
* 1 11040
+ 10836 11122
* 5 11044
+ 733 11124
= 11125 10907
* 5 8
+ 733 59
= 11127 11128
spec 73 1 7534
spec 11129 10836 11130
refl 11123
law 11132
subst 11126 11122 10845 11131 11133
spec 11129 11040 11130
subst 11121 11123 10846 11134 11135
refl 11118
law 11137
subst 11120 11113 10846 11136 11138
+ 1 11115
= 11116 11140
refl 11114
law 11142
subst 11141 52 1 7542 11143
subst 11117 11118 11049 11139 11144
spec 7549 11041 7550
subst 11112 11114 11049 11145 11146
refl 11109
law 11148
subst 11111 11103 11049 11147 11149
+ 1 11106
= 11107 11151
= 11105 1
* 51 11041
+ 9618 11154
* 51 11045
+ 9618 11156
= 11157 1
+ 51 11154
+ 51 11156
= 11160 356
= 11156 1
* 51 11040
+ 55 11163
* 51 11044
+ 357 11165
= 11166 1
+ 1 11163
+ 5 11165
= 11169 8
= 11165 1
* 51 10836
+ 55 11172
* 51 733
+ 357 11174
= 11175 1
+ 1 11172
+ 5 11174
= 11178 8
spec 56 10836 1361
refl 11177
law 11181
subst 11179 11172 10836 11180 11182
+ 1 11174
= 11175 11184
refl 11173
law 11186
subst 11185 55 1 8034 11187
subst 11176 11177 11040 11183 11188
spec 8922 1 8923
spec 8921 10836 11190
subst 11171 11173 11040 11189 11191
refl 11168
law 11193
subst 11170 11163 11040 11192 11194
+ 1 11165
= 11166 11196
refl 11164
law 11198
subst 11197 55 1 8034 11199
subst 11167 11168 11041 11195 11200
spec 8921 11040 11190
subst 11162 11164 11041 11201 11202
refl 11159
law 11204
subst 11161 11154 11041 11203 11205
+ 1 11156
= 11157 11207
refl 11155
law 11209
subst 11208 9618 51 9633 11210
subst 11158 11159 11042 11206 11211
spec 9640 11041 9641
subst 11153 11155 11042 11212 11213
refl 11104
law 11215
subst 11152 11102 11042 11214 11216
subst 11108 11109 11050 11150 11217
spec 7650 1 7651
spec 7649 11042 11219
subst 11048 11104 11050 11218 11220
subst 11048 11050 10851 11101 11221
* 356 10853
* 7646 10856
= 11224 7647
= 10856 1
* 356 356
* 7646 7646
= 11228 1
+ 356 11040
spec 9492 11040 10079
* 1 356
+ 9638 11232
* 51 7646
* 5 7646
+ 11234 11235
= 11236 1
+ 356 11232
+ 7646 11235
= 11239 9491
= 11235 1
+ 52 10836
+ 7480 733
+ 1 733
= 11243 11244
refl 11242
law 11246
subst 11245 52 1 7542 11247
spec 7549 1 7550
subst 11241 11242 11040 11248 11249
refl 11238
law 11251
subst 11240 11232 11040 11250 11252
+ 1 11235
= 11236 11254
= 11234 1
+ 9618 357
= 11257 1
+ 51 55
+ 51 357
= 11260 356
refl 11259
law 11262
subst 11261 55 1 8034 11263
+ 1 357
= 11257 11265
refl 9639
law 11267
subst 11266 9618 51 9633 11268
subst 11258 11259 356 11264 11269
spec 9640 1 9641
subst 11256 9639 356 11270 11271
refl 11233
law 11273
subst 11255 9638 356 11272 11274
subst 11237 11238 11230 11253 11275
spec 7649 356 11219
subst 11229 11233 11230 11276 11277
subst 11229 11230 11042 11231 11278
* 356 208
* 7646 6
= 11281 7647
refl 11280
law 11283
subst 11282 208 356 10101 11284
* 1 6
= 10856 11286
refl 10853
law 11288
subst 11287 208 356 10101 11289
subst 11226 11280 11227 11285 11290
subst 11226 11227 11042 11279 11291
refl 11223
law 11293
subst 11225 10853 11042 11292 11294
* 1 10856
= 10857 11296
refl 10854
law 11298
subst 11297 208 356 10101 11299
subst 11039 11223 11043 11295 11300
subst 11039 11043 10851 11222 11301
refl 10855
law 11303
subst 11038 10854 10851 11302 11304
subst 10860 11020 10861 11037 11305
subst 10860 10861 10852 11019 11306
subst 10859 10855 10852 11307 11304
+ 51 356
+ 51 11040
* 11309 11310
+ 51 7646
+ 51 11044
* 11312 11313
= 11314 1
+ 1 11049
+ 51 11316
+ 11310 11317
+ 5 11051
+ 51 11319
+ 11313 11320
= 11321 1
+ 11040 11317
+ 51 11323
+ 11044 11320
+ 51 11325
= 11326 356
= 11325 1
+ 10836 11317
+ 1 11329
+ 733 11320
+ 5 11331
= 11332 8
= 11331 1
+ 10836 11316
+ 51 11335
+ 733 11319
+ 51 11337
= 11338 356
= 11337 1
spec 11073 11049 11074
subst 11340 11067 10849 11078 11341
refl 11336
law 11343
subst 11339 11335 10849 11342 11344
spec 10909 11316 10916
subst 11334 11336 10877 11345 11346
refl 11330
law 11348
subst 11333 11329 10877 11347 11349
spec 11080 11317 11081
subst 11328 11330 10878 11350 11351
subst 11328 10878 10851 10879 11352
refl 11324
law 11354
subst 11327 11323 10851 11353 11355
+ 11313 1
+ 51 11079
= 11357 11358
spec 9493 11040 9494
spec 11359 11317 11360
subst 11322 11324 10852 11356 11361
* 51 11310
* 356 11310
+ 11363 11364
* 51 11313
* 7646 11313
+ 11366 11367
= 11368 1
+ 11310 11364
+ 11313 11367
= 11371 11357
= 11367 1
+ 1 10845
+ 11310 11374
+ 5 10862
+ 11313 11376
= 11377 1
+ 11040 11374
+ 51 11379
+ 11044 11376
+ 51 11381
= 11382 356
= 11381 1
+ 10836 11374
+ 1 11385
+ 733 11376
+ 5 11387
= 11388 8
spec 11073 10845 11074
refl 11386
law 11391
subst 11389 11385 11049 11390 11392
spec 11080 11374 11081
subst 11384 11386 11316 11393 11394
refl 11380
law 11396
subst 11383 11379 11316 11395 11397
spec 11359 11374 11360
subst 11378 11380 11317 11398 11399
* 1 11310
+ 11363 11401
* 5 11313
+ 11366 11403
= 11404 1
+ 11310 11401
+ 11313 11403
= 11407 11357
= 11403 1
+ 52 11122
+ 7480 11124
= 11411 1
+ 1 11122
+ 5 11124
= 11414 8
refl 11413
law 11416
subst 11415 11122 10845 11131 11417
+ 1 11124
= 11411 11419
refl 11410
law 11421
subst 11420 52 1 7542 11422
subst 11412 11413 11374 11418 11423
spec 7549 11040 7550
subst 11409 11410 11374 11424 11425
refl 11406
law 11427
subst 11408 11401 11374 11426 11428
+ 1 11403
= 11404 11430
= 11366 1
+ 9618 11163
+ 9618 11165
= 11434 1
+ 51 11163
+ 51 11165
= 11437 356
refl 11436
law 11439
subst 11438 11163 11040 11192 11440
= 11434 11196
refl 11433
law 11443
subst 11442 9618 51 9633 11444
subst 11435 11436 11310 11441 11445
spec 9640 11040 9641
subst 11432 11433 11310 11446 11447
refl 11402
law 11449
subst 11431 11363 11310 11448 11450
subst 11405 11406 11375 11429 11451
spec 7649 11310 11219
subst 11373 11402 11375 11452 11453
subst 11373 11375 11317 11400 11454
refl 11370
law 11456
subst 11372 11364 11317 11455 11457
+ 1 11367
= 11368 11459
refl 11365
law 11461
subst 11460 11363 11310 11448 11462
subst 11369 11370 11318 11458 11463
* 11312 1
+ 55 7647
= 11465 11466
spec 7650 356 7651
spec 11467 11310 11468
subst 11315 11365 11318 11464 11469
subst 11315 11318 10852 11362 11470
* 208 1
s 11472
* 11309 11473
* 11312 10842
= 11475 11465
= 10842 1
+ 11040 51
+ 11044 51
= 11479 1
+ 51 10836
+ 1 11481
spec 8954 10836 8956
+ 10836 51
+ 1 11484
+ 733 51
+ 5 11486
= 11487 8
= 10907 11244
spec 15 10836 1361
spec 11489 51 11490
refl 11485
law 11492
subst 11488 11484 11481 11491 11493
spec 11080 51 11081
subst 11480 11485 11482 11494 11495
subst 11480 11482 11310 11483 11496
s 11040
= 1 11479
+ 11040 0
s 11500
+ 11044 0
s 11502
= 11503 208
add0 11040
law 11505
refl 11501
law 11507
subst 11504 11500 11040 11506 11508
addS 11040 0
law 11510
subst 11480 11501 11498 11509 11511
refl 11478
law 11513
subst 11499 11478 11498 11512 11514
= 10842 208
= 10841 1
* 356 1
* 7646 5
= 11519 1
+ 55 10836
+ 357 733
= 11522 11244
refl 11521
law 11524
subst 11523 55 1 8034 11525
spec 7649 1 11219
subst 11520 11521 11040 11526 11527
= 10841 64
refl 11472
law 11530
subst 11529 208 356 10101 11531
subst 11517 11518 11040 11528 11532
refl 11473
law 11534
subst 11516 11472 11040 11533 11535
subst 11477 11498 11478 11515 11536
subst 11477 11478 11310 11497 11537
refl 11474
law 11539
subst 11476 11473 11310 11538 11540
* 1 10842
= 10843 11542
s 208
= 389 1
+ 356 51
+ 7646 51
= 11547 1
+ 51 10082
+ 51 10057
= 11550 356
refl 11549
law 11552
subst 11551 10082 356 10084 11553
spec 9492 51 10079
subst 11548 11549 11309 11554 11555
s 356
= 1 11547
+ 356 0
s 11559
+ 7646 0
s 11561
= 11562 208
add0 356
law 11564
refl 11560
law 11566
subst 11563 11559 356 11565 11567
addS 356 0
law 11569
subst 11548 11560 11557 11568 11570
refl 11546
law 11572
subst 11558 11546 11557 11571 11573
= 389 208
refl 11544
law 11576
subst 11575 208 356 10101 11577
subst 11545 11557 11546 11574 11578
subst 11545 11546 11309 11556 11579
* 11544 11473
refl 11581
law 11582
subst 11543 11544 11309 11580 11583
subst 10844 11474 11311 11541 11584
subst 10844 11311 10852 11471 11585
subst 10844 10852 10855 11308 11586
subst 10839 208 5 10840 11587
mp 10832 10833 11588
intro 11589
mp 10829 1361 11590
intro 11591
gen 11592
mp 211 10822 11593
intro 11594
dne 11595
intro 11596
gen 11597
mp 741 10820 11598
intro 11599
spec 213 1 1361
imp 677 2204
spec 204 0 1361
spec 11602 1 11603
mp 677 11604 1361
mp 2203 11605 2126
intro 11606
mp 207 11601 11607
intro 11608
gen 11609
mp 732 11600 11610
intro 11611
= 8 261
imp 11613 89
all 11614
imp 11615 89
imp 11616 716
imp 677 11617
all 11618
imp 11619 720
imp 11620 89
imp 11621 89
imp 677 11622
imp 11623 89
imp 11624 89
all 11625
imp 11626 89
imp 728 11627
all 11628
= 8 0
imp 11630 89
all 11631
imp 11632 89
imp 11633 716
imp 677 11634
all 11635
imp 11636 215
imp 11637 89
imp 11638 89
imp 677 11639
imp 11640 89
imp 11641 89
all 11642
imp 11643 89
ind 728
= 59 183
imp 11646 89
all 11647
imp 11648 89
imp 11633 11649
imp 677 11650
all 11651
imp 117 89
imp 11652 11653
imp 11654 89
imp 11655 89
imp 460 11656
imp 11657 89
spec 11642 208 1361
mp 460 1361 10023
= 356 0
imp 11661 89
all 11662
imp 11663 89
spec 196 0 1361
imp 123 677
imp 673 11666
all 11667
spec 140 51 1361
spec 11668 1 11669
spec 11667 0 11670
mp 677 11671 1361
mp 11633 11672 1361
mp 11664 11665 11673
intro 11674
dne 11675
intro 11676
intro 11677
gen 11678
mp 11652 1361 11679
mp 117 11680 3517
intro 11681
mp 11655 11660 11682
intro 11683
mp 11658 11659 11684
intro 11685
mp 11644 11645 11686
= 8 238
imp 11688 89
all 11689
imp 11690 89
imp 11691 716
imp 677 11692
all 11693
imp 921 89
imp 11694 11695
imp 11696 89
imp 11697 89
imp 677 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
* 5 183
= 356 11704
imp 11705 89
all 11706
imp 11707 89
* 17 261
= 59 11709
imp 11710 89
all 11711
imp 11712 89
imp 11616 11713
imp 677 11714
all 11715
= 128 11704
imp 11717 89
all 11718
imp 11719 89
imp 11720 89
imp 11716 11721
imp 11722 89
imp 11723 89
imp 11708 11724
imp 11725 89
spec 11701 11286 1361
= 356 183
imp 11728 89
all 11729
imp 11730 89
spec 684 1 1361
spec 683 6 11732
mp 677 11733 1361
spec 460 5 1361
mp 11731 11734 11735
mp 11708 1361 11736
= 1 183
imp 11738 89
= 70 127
imp 11740 89
all 11741
imp 11742 89
= 70 163
imp 11744 89
all 11745
imp 11746 89
imp 11743 11747
spec 697 1 1361
spec 696 5 11749
spec 11748 183 11750
imp 757 384
imp 677 11752
spec 11753 1 1361
mp 677 11754 1361
spec 699 17 9325
spec 224 183 9323
mp 11616 11757 1361
mp 11739 11758 1361
mp 278 11756 11759
mp 712 11755 11760
mp 716 11751 11761
mp 11713 1361 11762
intro 11763
= 64 11704
spec 11711 5 1361
= 9446 11709
subst 1138 1 183 1361 1849
* 1 261
= 266 11769
spec 66 183 1361
spec 11770 5 11771
subst 11767 183 1 11768 11772
mp 11765 11766 11773
intro 11774
mp 11713 1361 11775
intro 11776
mp 11739 11764 11777
intro 11778
dne 11779
intro 11780
intro 11781
gen 11782
mp 11716 1361 11783
= 8 11704
imp 11785 89
all 11786
imp 11787 89
spec 2191 1 2192
spec 6947 11286 11789
mp 136 11790 1361
spec 707 1 1361
spec 706 6 11792
mp 11731 11793 11735
mp 11788 11791 11794
mp 11720 11784 11795
intro 11796
mp 11723 11737 11797
intro 11798
mp 11726 11727 11799
intro 11800
intro 11801
mp 136 1361 1361
intro 11803
intro 11804
mp 721 1361 11805
intro 11806
dne 11807
mp 136 11802 11808
intro 11809
mp 719 1361 1361
intro 11811
intro 11812
mp 721 1361 11813
intro 11814
dne 11815
mp 719 11810 11816
intro 11817
mp 722 1361 1361
intro 11819
intro 11820
mp 724 1361 11821
intro 11822
dne 11823
mp 722 11818 11824
intro 11825
mp 724 1361 6064
intro 11827
dne 11828
mp 677 11826 11829
intro 11830
mp 725 11831 1361
mp 11703 1361 11832
intro 11833
gen 11834
mp 727 1361 11835
intro 11836
dne 11837
intro 11838
gen 11839
mp 11629 11687 11840
gen 11841
mp 730 11612 11842
intro 11843
+ 7483 1
= 11845 69
imp 11846 89
all 11847
imp 11848 89
= 25 7483
imp 11850 89
all 11851
imp 11852 89
= 128 8311
imp 11854 89
all 11855
imp 11856 89
+ 8311 1
= 11858 5
imp 11859 89
all 11860
imp 11861 89
imp 11862 136
imp 11857 11863
spec 6948 7480 6949
spec 11864 59 11865
= 5 7480
spec 2745 7480 2746
= 1 7483
refl 7480
law 11870
subst 11869 7480 5 7506 11871
mp 11867 11868 11872
mp 11853 11866 11873
= 11858 163
imp 11875 89
all 11876
imp 11877 89
imp 677 11878
imp 9136 11879
= 162 2195
imp 11881 89
all 11882
imp 11883 89
imp 123 11884
imp 3432 11885
all 11886
= 2180 127
imp 11888 89
all 11889
imp 11890 89
* 240 17
+ 11892 1
= 11893 163
imp 11894 89
all 11895
imp 11896 89
imp 123 11897
imp 11891 11898
all 11899
all 11900
spec 172 5 1361
spec 11901 5 11902
spec 11887 51 11903
spec 11880 1 11904
mp 6099 11905 6101
mp 677 11906 1361
mp 11849 11874 11907
intro 11908
gen 11909
gen 11910
mp 708 11844 11911
intro 11912
+ 3362 1
= 11914 10057
imp 11915 89
all 11916
imp 11917 89
= 3303 18
imp 11919 89
all 11920
imp 11921 89
imp 11922 2969
all 11923
spec 181 5 1361
spec 11924 1 11925
spec 179 51 11926
= 184 10057
imp 11928 89
all 11929
imp 11930 89
= 11914 183
imp 11932 89
all 11933
imp 11934 89
+ 3367 1
= 11936 261
imp 11937 89
all 11938
imp 11939 89
= 11936 5
imp 11941 89
all 11942
imp 11943 89
imp 3537 11944
imp 11940 11945
+ 3287 1
= 11947 17
imp 11948 89
all 11949
imp 11950 89
= 11947 5
imp 11952 89
all 11953
imp 11954 89
imp 123 11955
imp 11951 11956
all 11957
spec 140 10057 1361
spec 11958 6 11959
spec 11946 10082 11960
= 10057 6
imp 10060 11944
spec 125 10057 1361
spec 11963 6 11964
refl 6
law 11966
subst 11738 6 7646 10072 11967
subst 10060 7646 6 11968 10058
mp 11962 11965 11969
mp 11935 11961 11970
= 7 10057
imp 11972 89
all 11973
imp 11974 89
= 429 183
imp 11976 89
all 11977
imp 11978 89
imp 201 3537
imp 11979 11980
spec 6162 208 6163
spec 11981 10082 11982
mp 188 11983 1361
= 208 10082
spec 3546 10082 3547
subst 10085 10082 356 10084 10099
subst 3545 356 10082 11987 10101
mp 11985 11986 11988
mp 11975 11984 11989
mp 11931 11971 11990
mp 11918 11927 11991
intro 11992
gen 11993
gen 11994
mp 701 11913 11995
intro 11996
= 7975 742
imp 11998 89
all 11999
imp 12000 89
* 127 64
= 12002 69
spec 11999 64 1361
* 142 8128
= 12005 1
* 686 5
* 2195 17
= 12008 9446
refl 12007
law 12010
subst 12009 686 17 1361 12011
= 1 12008
spec 8826 1 8827
spec 8356 5 12014
subst 12013 12007 12002 12015 12011
subst 12006 12007 69 12012 12016
mp 12003 12004 12017
intro 12018
mp 12001 1361 12019
intro 12020
gen 12021
mp 689 1361 12022
intro 12023
dne 12024
intro 12025
gen 12026
gen 12027
gen 12028
mp 698 11997 12029
intro 12030
+ 9618 1
= 12032 69
imp 12033 89
all 12034
imp 12035 89
= 356 9618
imp 12037 89
all 12038
imp 12039 89
= 12032 5
imp 12041 89
all 12042
imp 12043 89
imp 12044 677
imp 12040 12045
spec 11668 9618 11669
spec 12046 59 12047
= 51 9618
spec 1812 9618 1813
= 1 9618
refl 9618
law 12052
subst 12051 9618 51 9633 12053
mp 12049 12050 12054
mp 12040 12048 12055
= 12032 163
imp 12057 89
all 12058
imp 12059 89
imp 677 12060
imp 859 12061
= 7005 2195
imp 12063 89
all 12064
imp 12065 89
imp 123 12066
imp 753 12067
all 12068
spec 7020 5 7021
spec 12069 51 12070
spec 12062 1 12071
mp 673 12072 1361
mp 677 12073 1361
mp 12036 12056 12074
intro 12075
intro 12076
gen 12077
gen 12078
mp 685 12031 12079
intro 12080
= 0 364
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 362 12086
imp 12087 89
= 0 399
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 397 12093
imp 12094 89
imp 1671 12095
= 0 413
imp 12097 89
all 12098
imp 12099 89
imp 12100 89
imp 412 12101
imp 12102 89
imp 1726 12103
imp 12104 89
imp 12096 12105
imp 12106 89
imp 6135 12107
imp 375 12108
all 12109
all 12110
imp 12088 89
imp 12111 12112
imp 12113 89
imp 12114 89
imp 12088 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
spec 666 0 1361
* 51 0
s 12122
= 356 12123
imp 12124 89
all 12125
imp 12126 89
* 1 12123
+ 12128 0
= 0 12129
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 12127 12134
imp 12135 89
* 183 0
s 12137
= 7 12138
imp 12139 89
all 12140
imp 12141 89
* 1 12138
+ 12143 5
= 0 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12142 12149
imp 12150 89
* 391 0
s 12152
= 390 12153
imp 12154 89
all 12155
imp 12156 89
* 1 12153
+ 12158 6
= 0 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12157 12164
imp 12165 89
imp 1057 12166
= 7 12153
imp 12168 89
all 12169
imp 12170 89
+ 12158 5
= 0 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12171 12177
imp 12178 89
imp 1058 12179
imp 12180 89
imp 12167 12181
imp 12182 89
imp 12151 12183
imp 375 12184
all 12185
all 12186
imp 12136 89
imp 12187 12188
imp 12189 89
imp 12190 89
imp 12136 12191
imp 12192 89
spec 12118 0 1361
+ 51 0
= 12195 12123
spec 12125 0 1361
= 12195 1
= 1 12123
= 12123 208
mul0 51
law 12201
refl 12123
law 12203
subst 12200 12122 0 12202 12204
subst 12199 12123 51 12205 12204
add0 51
law 12207
subst 12198 51 12123 12206 12208
mp 12196 12197 12209
intro 12210
mp 12127 1361 12211
* 0 12123
+ 12213 0
= 0 12214
spec 12131 0 1361
= 1 12214
= 12214 1
+ 0 0
add0 0
law 12220
= 12214 10087
= 12213 1
* 0 51
spec 49 51 1361
= 12213 48
refl 12213
law 12227
subst 12226 12123 51 12205 12228
subst 12223 12224 0 12225 12229
refl 12214
law 12231
subst 12222 12213 0 12230 12232
subst 12218 12219 0 12221 12233
subst 12217 12214 0 12234 12232
mp 12215 12216 12235
intro 12236
mp 12133 12212 12237
intro 12238
mp 12136 1361 12239
mp 12187 1361 6175
mp 12136 12241 12239
intro 12242
mp 12190 12240 12243
intro 12244
mp 12193 12194 12245
intro 12246
mp 12120 12121 12247
intro 12248
gen 12249
mp 669 12081 12250
intro 12251
imp 1135 119
imp 3989 12253
all 12254
all 12255
imp 638 12256
all 12257
= 239 358
imp 12259 89
all 12260
imp 12261 89
+ 363 142
= 17 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12262 12268
imp 12269 89
imp 12270 89
imp 1709 12271
imp 12272 89
imp 12273 89
imp 371 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
imp 1720 119
imp 12282 12283
all 12284
all 12285
ind 638
imp 375 553
all 12288
all 12289
imp 12290 442
imp 12291 89
imp 12292 89
imp 371 12293
imp 12294 89
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
all 12299
imp 12300 89
imp 12301 206
spec 455 17 1361
spec 12302 1 12303
mp 1720 12304 1361
subst 1138 1 0 12305 1849
spec 12302 5 12303
mp 12282 12307 1361
subst 2084 0 1 12306 12308
intro 12309
intro 12310
gen 12311
gen 12312
mp 12286 12287 12313
= 17 208
imp 3900 12315
imp 3992 2084
imp 12317 89
imp 12316 12318
imp 12319 89
imp 12320 89
imp 2782 12321
imp 12322 89
imp 12323 89
all 12324
imp 644 385
imp 380 12326
all 12327
imp 12328 209
imp 12328 89
imp 12330 119
imp 12331 89
imp 12329 12332
imp 12333 89
imp 12334 89
imp 2832 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 3828 12340
imp 495 592
all 12342
imp 12343 209
imp 12343 89
imp 12345 119
imp 12346 89
imp 12344 12347
imp 12348 89
imp 12349 89
imp 2860 12350
imp 12351 89
imp 12352 89
all 12353
imp 12354 89
imp 4005 12355
all 12356
spec 609 127 1361
spec 12357 17 12358
spec 12341 5 12359
mp 3989 12360 1361
imp 12328 12315
imp 12330 2084
imp 12363 89
imp 12362 12364
imp 12365 89
imp 12366 89
imp 2832 12367
imp 12368 89
imp 12369 89
all 12370
imp 4304 209
imp 4306 119
imp 12373 89
imp 12372 12374
imp 12375 89
imp 12376 89
imp 2484 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 3890 12382
imp 490 2313
all 12384
all 12385
imp 12386 524
imp 12387 89
imp 12388 89
imp 371 12389
imp 12390 89
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
all 12395
imp 12396 89
imp 539 2372
all 12398
all 12399
imp 12400 572
imp 12401 89
imp 12402 89
imp 371 12403
imp 12404 89
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 544 592
all 12412
imp 12413 209
imp 12413 89
imp 12415 119
imp 12416 89
imp 12414 12417
imp 12418 89
imp 12419 89
imp 12411 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12397 12425
all 12426
spec 609 142 1361
spec 12427 127 12428
spec 12383 5 12429
mp 3804 12430 1361
= 127 17
mp 12363 1361 1361
intro 12433
intro 12434
mp 12365 1361 12435
intro 12436
dne 12437
mp 12330 12438 1361
subst 7297 17 1 12439 7304
= 2422 2459
imp 12441 89
all 12442
imp 12443 89
+ 2464 240
= 17 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12444 12450
imp 12451 89
imp 12452 89
imp 2456 12453
imp 12454 89
imp 12455 89
imp 371 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 2484 2084
imp 12464 12465
= 184 1531
imp 12467 89
all 12468
imp 12469 89
imp 12470 2372
all 12471
all 12472
* 3831 5
s 12474
= 239 12475
imp 12476 89
all 12477
imp 12478 89
* 1 12475
+ 12480 142
= 17 12481
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 12479 12486
imp 12487 89
imp 12488 89
imp 12473 12489
imp 12490 89
imp 12491 89
imp 371 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12497 89
all 12498
imp 12499 89
= 429 12475
imp 12501 89
all 12502
imp 12503 89
+ 12480 127
= 17 12505
imp 12506 89
all 12507
imp 12508 89
imp 12509 89
imp 12504 12510
imp 12511 89
imp 12512 89
imp 12473 12513
imp 12514 89
imp 12515 89
imp 371 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 12524 119
imp 12500 12525
all 12526
spec 12527 5 1361
spec 12466 1 12528
mp 2808 12529 1361
mp 2832 12530 1361
subst 2084 1 17 12440 12531
= 127 6
imp 12328 12533
= 127 5
imp 12330 12535
imp 12536 89
imp 12534 12537
mp 12536 1361 1361
intro 12539
intro 12540
mp 12538 1361 12541
intro 12542
dne 12543
mp 12330 12544 1361
subst 6602 5 17 12532 12545
mp 12432 1361 12546
intro 12547
mp 12362 1361 1361
intro 12549
intro 12550
mp 12365 1361 12551
intro 12552
dne 12553
mp 12328 12554 1361
subst 7297 17 208 12555 7304
= 183 208
subst 12557 5 1 12531 11967
subst 10056 208 17 12556 12558
mp 12534 1361 1361
intro 12560
intro 12561
mp 12538 1361 12562
intro 12563
dne 12564
mp 12328 12565 1361
subst 6602 6 17 12559 12566
mp 12432 1361 12567
intro 12568
mp 12330 12548 12569
intro 12570
dne 12571
intro 12572
mp 12366 1361 1361
intro 12574
intro 12575
mp 12368 1361 12576
intro 12577
dne 12578
mp 12366 12573 12579
intro 12580
mp 2832 1361 1361
intro 12582
intro 12583
mp 12368 1361 12584
intro 12585
dne 12586
mp 2832 12581 12587
intro 12588
mp 12369 12589 1361
mp 12432 1361 12590
intro 12591
gen 12592
mp 12371 12431 12593
intro 12594
dne 12595
intro 12596
mp 12320 1361 1361
intro 12598
intro 12599
mp 12322 1361 12600
intro 12601
dne 12602
mp 12320 12597 12603
intro 12604
mp 2782 1361 1361
intro 12606
intro 12607
mp 12322 1361 12608
intro 12609
dne 12610
mp 2782 12605 12611
intro 12612
mp 12323 12613 1361
mp 37 1361 12614
intro 12615
gen 12616
mp 12325 12361 12617
intro 12618
dne 12619
intro 12620
intro 12621
gen 12622
gen 12623
intro 12624
gen 12625
mp 12258 12314 12626
gen 12627
mp 640 12252 12628
intro 12629
imp 12325 89
= 127 208
imp 12328 12632
= 127 1
imp 12330 12634
imp 12635 89
imp 12633 12636
imp 12637 89
imp 12638 89
imp 2832 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
s 10691
= 7 12645
imp 12646 89
all 12647
imp 12648 89
* 1 12645
+ 12650 5
= 127 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
imp 12649 12656
imp 12657 89
imp 12658 89
all 12659
imp 4336 89
all 12661
imp 12662 89
all 12663
spec 483 5 1361
spec 12664 1 12665
spec 481 127 12666
= 142 208
imp 4304 12668
imp 4306 6602
imp 12670 89
imp 12669 12671
imp 12672 89
imp 12673 89
imp 2484 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
spec 12677 1 1361
= 142 364
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 362 12685
imp 12686 89
= 485 300
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 298 12692
imp 12693 89
= 485 399
imp 12695 89
all 12696
imp 12697 89
imp 12698 89
imp 397 12699
imp 12700 89
imp 1160 12701
= 485 413
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 412 12707
imp 12708 89
imp 1162 12709
imp 12710 89
imp 12702 12711
imp 12712 89
imp 12694 12713
imp 1218 12714
all 12715
all 12716
= 184 1223
imp 12718 89
all 12719
imp 12720 89
+ 1228 17
= 142 12722
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
imp 12721 12727
imp 12728 89
imp 12729 89
imp 12717 12730
imp 12731 89
imp 12732 89
imp 12687 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
spec 2830 17 1361
= 356 4417
imp 12740 89
all 12741
imp 12742 89
+ 4422 0
= 127 12744
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
imp 12743 12749
imp 12750 89
* 391 142
s 12752
= 390 12753
imp 12754 89
all 12755
imp 12756 89
* 1 12753
+ 12758 6
= 240 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12757 12764
imp 12765 89
imp 546 12766
= 7 12753
imp 12768 89
all 12769
imp 12770 89
+ 12758 5
= 240 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12771 12777
imp 12778 89
imp 548 12779
imp 12780 89
imp 12767 12781
imp 12782 89
imp 1030 12783
imp 539 12784
all 12785
all 12786
imp 12787 12659
imp 12788 89
imp 12789 89
imp 12751 12790
imp 12791 89
spec 12736 5 1361
mp 12751 1361 1361
= 429 2457
imp 12795 89
all 12796
imp 12797 89
* 1064 240
s 12799
= 390 12800
imp 12801 89
all 12802
imp 12803 89
* 1 12800
+ 12805 6
= 485 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12804 12811
imp 12812 89
imp 3245 12813
= 7 12800
imp 12815 89
all 12816
imp 12817 89
+ 12805 5
= 485 12819
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 12818 12824
imp 12825 89
imp 3247 12826
imp 12827 89
imp 12814 12828
imp 12829 89
imp 5439 12830
imp 12798 12831
* 391 485
s 12833
= 390 12834
imp 12835 89
all 12836
imp 12837 89
* 1 12834
+ 12839 6
= 376 12840
imp 12841 89
all 12842
imp 12843 89
imp 12844 89
imp 12838 12845
imp 12846 89
imp 1537 12847
= 7 12834
imp 12849 89
all 12850
imp 12851 89
+ 12839 5
= 376 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 12852 12858
imp 12859 89
imp 1539 12860
imp 12861 89
imp 12848 12862
imp 12863 89
imp 888 12864
imp 3835 12865
all 12866
spec 12867 5 1361
spec 12832 1 12868
= 3457 1100
imp 12870 89
all 12871
imp 12872 89
imp 5679 3537
imp 5943 12874
spec 6162 485 6163
spec 12875 486 12876
mp 539 12877 1361
spec 117 485 1361
mp 12873 12878 12879
mp 1104 12869 12880
mp 1030 12881 1361
intro 12882
intro 12883
gen 12884
gen 12885
mp 12787 1361 12886
mp 12658 12887 1361
intro 12888
mp 12789 12794 12889
intro 12890
mp 12792 12793 12891
intro 12892
mp 12738 12739 12893
intro 12894
mp 2832 1361 12895
* 1108 17
s 12897
= 390 12898
imp 12899 89
all 12900
imp 12901 89
* 1 12898
+ 12903 6
= 127 12904
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
imp 12902 12909
imp 12910 89
= 239 12898
imp 12912 89
all 12913
imp 12914 89
+ 12903 142
= 127 12916
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12915 12921
imp 12922 89
* 3777 127
s 12924
= 2422 12925
imp 12926 89
all 12927
imp 12928 89
* 1 12925
+ 12930 240
= 142 12931
imp 12932 89
all 12933
imp 12934 89
imp 12935 89
imp 12929 12936
imp 12937 89
= 7 12925
imp 12939 89
all 12940
imp 12941 89
+ 12930 5
= 142 12943
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 12942 12948
imp 12949 89
imp 12950 6602
imp 12938 12951
* 3839 142
s 12953
= 184 12954
imp 12955 89
all 12956
imp 12957 89
* 1 12954
+ 12959 17
= 240 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12958 12965
imp 12966 89
= 7 12954
imp 12968 89
all 12969
imp 12970 89
+ 12959 5
= 240 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12971 12977
imp 12978 89
imp 12979 119
imp 12967 12980
all 12981
imp 5439 119
imp 5427 12983
all 12984
all 12985
= 376 329
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 327 12991
imp 12992 89
= 376 341
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
imp 340 12998
imp 12999 89
imp 13000 119
imp 12993 13001
all 13002
all 13003
all 13004
spec 354 17 1361
spec 13005 5 13006
spec 12986 238 13007
spec 12982 127 13008
spec 12952 208 13009
mp 12923 13010 1361
imp 12328 12911
= 7 12898
imp 13013 89
all 13014
imp 13015 89
+ 12903 5
= 127 13017
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
imp 13016 13022
imp 13023 89
imp 12330 13024
imp 13025 89
imp 13012 13026
= 2422 241
imp 13028 89
all 13029
imp 13030 89
= 5218 486
imp 13032 89
all 13033
imp 13034 89
* 486 127
s 13036
= 7 13037
imp 13038 89
all 13039
imp 13040 89
* 1 13037
+ 13042 5
= 142 13043
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
imp 13041 13048
imp 13049 89
= 390 12925
imp 13051 89
all 13052
imp 13053 89
+ 12930 6
= 142 13055
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 13054 13060
imp 13061 89
imp 4304 13062
imp 4306 12950
imp 13064 89
imp 13063 13065
imp 13066 89
imp 13050 13067
imp 13035 13068
imp 1104 12784
all 13070
spec 13071 142 1361
spec 13069 1 13072
spec 107 238 1361
mp 13031 13073 13074
mp 12658 13075 1361
mp 13012 1361 1361
intro 13077
intro 13078
mp 13027 13076 13079
intro 13080
dne 13081
mp 12328 13082 1361
mp 12911 13011 13083
intro 13084
mp 12633 1361 13085
spec 12952 1 13009
mp 12923 13087 1361
mp 13025 1361 1361
intro 13089
intro 13090
mp 13027 13076 13091
intro 13092
dne 13093
mp 12330 13094 1361
mp 13024 13088 13095
intro 13096
mp 12635 13086 13097
intro 13098
mp 12638 12896 13099
intro 13100
mp 12641 12680 13101
intro 13102
mp 12679 1361 13103
intro 13104
gen 13105
mp 12660 12667 13106
intro 13107
dne 13108
intro 13109
mp 523 1361 1361
intro 13111
intro 13112
mp 525 1361 13113
intro 13114
dne 13115
mp 523 13110 13116
intro 13117
mp 507 1361 1361
intro 13119
intro 13120
mp 525 1361 13121
intro 13122
dne 13123
mp 507 13118 13124
intro 13125
mp 526 1361 1361
intro 13127
intro 13128
mp 528 1361 13129
intro 13130
dne 13131
mp 526 13126 13132
intro 13133
mp 528 1361 5172
intro 13135
dne 13136
mp 371 13134 13137
intro 13138
mp 529 13139 1361
mp 12644 1361 13140
intro 13141
gen 13142
mp 531 1361 13143
intro 13144
dne 13145
mp 12631 1361 13146
intro 13147
gen 13148
mp 534 1361 13149
intro 13150
dne 13151
intro 13152
gen 13153
gen 13154
gen 13155
mp 610 12630 13156
intro 13157
imp 316 89
all 13159
+ 836 5
= 13161 17
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 340 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
* 208 5
spec 472 13172 1361
spec 13171 17 13173
imp 348 89
all 13175
imp 13176 89
spec 13175 1 1361
= 13161 240
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 340 13183
imp 13184 89
imp 13185 348
* 766 1
+ 13187 5
= 13188 485
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
imp 4179 13193
imp 13194 89
imp 13195 4188
all 13196
= 309 376
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 298 13202
imp 13203 89
= 376 300
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 298 13209
imp 13210 89
imp 13204 13211
all 13212
all 13213
spec 477 127 1361
spec 13214 17 13215
spec 13197 5 13216
spec 13186 1 13217
mp 316 13218 1361
mp 307 13178 13219
intro 13220
mp 13177 1361 13221
intro 13222
gen 13223
mp 13160 13174 13224
intro 13225
dne 13226
gen 13227
gen 13228
gen 13229
mp 484 13158 13230
intro 13231
mp 298 1361 1361
intro 13233
intro 13234
mp 315 1361 13235
intro 13236
dne 13237
mp 298 1361 13238
mp 313 1361 1361
intro 13240
intro 13241
mp 315 1361 13242
intro 13243
dne 13244
spec 331 1 1361
= 240 1
+ 6886 17
= 13248 42
= 836 328
spec 66 294 1361
spec 13250 1 13251
refl 309
law 13253
subst 13249 308 299 13252 13254
= 1 13248
subst 13256 309 142 1361 13254
subst 13247 309 300 13255 13257
mp 301 13246 13258
intro 13259
mp 333 1361 13260
intro 13261
gen 13262
mp 312 13245 13263
intro 13264
dne 13265
mp 304 13239 13266
intro 13267
intro 13268
gen 13269
gen 13270
gen 13271
gen 13272
mp 478 13232 13273
intro 13274
= 279 183
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 278 13280
imp 13281 89
imp 13282 89
all 13283
imp 13284 89
imp 471 13285
all 13286
= 7 183
imp 13288 89
all 13289
imp 13290 89
+ 10823 5
= 13292 0
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13291 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
ind 471
+ 58 0
= 13304 0
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 460 13309
imp 13310 89
spec 13300 0 1361
* 208 0
+ 13313 0
= 13314 0
spec 13306 0 1361
* 6 0
+ 13317 0
= 13318 1
mul0 208
law 13320
add0 13313
law 13322
subst 13319 13313 0 13321 13323
mp 13315 13316 13324
intro 13325
mp 13308 11660 13326
intro 13327
mp 13311 13312 13328
intro 13329
mp 13302 13303 13330
+ 249 5
= 13332 261
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 9114 13337
imp 13338 89
imp 13339 89
all 13340
imp 13341 89
mp 465 1361 1361
intro 13343
intro 13344
mp 467 1361 13345
intro 13346
dne 13347
+ 10229 5
= 13349 238
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
imp 9201 13354
imp 13355 89
imp 13356 89
all 13357
imp 13358 89
= 6 261
imp 13360 89
= 4456 238
imp 13362 89
all 13363
imp 13364 89
+ 249 183
= 13366 261
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
spec 13357 6 1361
imp 10056 89
= 1065 5
imp 13376 89
all 13377
imp 13378 89
imp 13375 13379
imp 3537 13380
spec 225 6 1361
spec 13381 261 13382
mp 6107 13383 1361
mp 13361 13384 1361
mp 13365 1361 13385
+ 266 6
= 13387 183
spec 13368 1 1361
+ 246 183
= 13390 1
s 279
+ 246 17
s 13393
= 13394 208
refl 13392
law 13396
subst 13395 279 17 1361 13397
addS 266 5
law 13399
subst 13391 13392 183 13398 13400
mp 13388 13389 13401
intro 13402
mp 13370 13386 13403
intro 13404
mp 13373 13374 13405
intro 13406
mp 13359 1361 13407
intro 13408
+ 249 0
= 13410 261
imp 13411 89
all 13412
imp 13413 89
imp 13414 89
imp 6994 13415
imp 13416 89
spec 13357 0 1361
spec 460 127 1361
mp 6994 1361 13419
* 261 208
+ 13421 0
= 13422 183
spec 13412 208 1361
* 238 6
+ 13425 0
= 13426 1
+ 266 261
+ 246 238
= 13429 1
+ 64 1
+ 64 183
= 13431 13432
= 1 238
subst 11738 6 261 1361 11967
refl 261
law 13436
subst 13434 261 6 13435 13437
+ 58 6
refl 13439
law 13440
subst 13433 6 261 13438 13441
subst 13430 13387 183 13401 13442
mulS 261 1
law 13444
add0 13421
law 13446
subst 13427 13421 13428 13445 13447
subst 13427 13428 183 13443 13448
mp 13423 13424 13449
intro 13450
mp 13414 13420 13451
intro 13452
mp 13417 13418 13453
intro 13454
mp 13359 1361 13455
intro 13456
mp 13361 13409 13457
intro 13458
dne 13459
mp 13359 1361 13460
intro 13461
gen 13462
mp 464 13348 13463
intro 13464
dne 13465
intro 13466
mp 278 1361 1361
intro 13468
intro 13469
mp 467 1361 13470
intro 13471
dne 13472
mp 278 13467 13473
mp 13342 1361 13474
intro 13475
gen 13476
mp 470 1361 13477
intro 13478
dne 13479
intro 13480
gen 13481
mp 13287 13331 13482
gen 13483
mp 473 13275 13484
intro 13485
imp 112 460
spec 190 0 1361
spec 13487 1 13488
mp 112 13489 2209
gen 13490
mp 461 13486 13491
intro 13492
= 17 0
= 239 4417
imp 13495 89
all 13496
imp 13497 89
+ 4422 142
= 127 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13498 13504
imp 13505 89
imp 4430 12634
imp 13506 13507
= 184 4379
imp 13509 89
all 13510
imp 13511 89
+ 4384 17
= 142 13513
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 13512 13518
imp 13519 89
= 7 4379
imp 13521 89
all 13522
imp 13523 89
+ 4384 5
= 142 13525
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13524 13530
imp 13531 89
imp 13532 119
imp 13520 13533
all 13534
= 485 329
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 327 13540
imp 13541 89
= 485 341
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 340 13547
imp 13548 89
imp 13549 119
imp 13542 13550
all 13551
all 13552
all 13553
spec 354 5 1361
spec 13554 1 13555
spec 352 0 13556
spec 13535 17 13557
spec 13508 0 13558
mp 441 13559 1361
mp 371 13560 1361
intro 13561
mp 441 1361 1361
intro 13563
intro 13564
mp 443 1361 13565
intro 13566
dne 13567
mp 441 13562 13568
intro 13569
mp 428 1361 1361
intro 13571
intro 13572
mp 443 1361 13573
intro 13574
dne 13575
mp 428 13570 13576
intro 13577
mp 444 1361 1361
intro 13579
intro 13580
mp 446 1361 13581
intro 13582
dne 13583
mp 444 13578 13584
intro 13585
mp 446 1361 5172
intro 13587
dne 13588
mp 371 13586 13589
intro 13590
mp 447 13591 1361
mp 13494 1361 13592
intro 13593
gen 13594
mp 449 1361 13595
intro 13596
dne 13597
mp 2082 1361 13598
intro 13599
gen 13600
mp 452 1361 13601
intro 13602
dne 13603
intro 13604
gen 13605
gen 13606
mp 456 13493 13607
intro 13608
+ 836 17
= 13610 240
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 327 13615
imp 13616 89
+ 7046 127
= 13618 485
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 6867 13623
imp 13624 89
= 7 6219
imp 13626 89
all 13627
imp 13628 89
+ 7046 5
= 13630 485
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 13629 13635
imp 13636 89
imp 13637 2084
imp 13625 13638
+ 7058 17
= 13640 376
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 6254 13645
imp 13646 89
= 7 6250
imp 13648 89
all 13649
imp 13650 89
+ 7058 5
= 13652 376
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
imp 13651 13657
imp 13658 89
imp 13659 119
imp 13647 13660
all 13661
= 267 491
imp 13663 89
all 13664
imp 13665 89
imp 13666 89
imp 265 13667
imp 13668 89
= 279 491
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 278 13674
imp 13675 89
imp 13676 119
imp 13669 13677
all 13678
all 13679
spec 291 142 1361
spec 13680 293 13681
spec 13662 5 13682
spec 13639 1 13683
+ 6224 5
= 485 13685
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
imp 13629 13690
imp 13691 89
imp 13692 13637
+ 7080 5
= 13694 376
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 879 13699
imp 13700 89
imp 888 13701
all 13702
= 491 300
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 298 13708
imp 13709 89
= 309 491
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 298 13715
imp 13716 89
imp 13710 13717
all 13718
all 13719
spec 320 142 1361
spec 13720 127 13721
spec 13703 17 13722
spec 13693 5 13723
mp 336 13724 1361
mp 13617 13684 13725
spec 13693 1 13723
mp 348 13727 1361
mp 13185 13726 13728
intro 13729
intro 13730
gen 13731
gen 13732
gen 13733
gen 13734
gen 13735
mp 355 13609 13736
intro 13737
mp 306 1361 13235
intro 13739
dne 13740
mp 298 1361 13741
spec 13612 1 1361
= 13248 1
subst 13744 300 142 6804 13255
mp 310 13743 13745
intro 13746
mp 13614 1361 13747
intro 13748
gen 13749
mp 303 6794 13750
intro 13751
dne 13752
mp 313 13742 13753
intro 13754
intro 13755
gen 13756
gen 13757
gen 13758
gen 13759
mp 321 13738 13760
intro 13761
imp 251 89
all 13763
= 247 13393
= 3597 3363
= 142 127
imp 13766 13767
= 3292 13
= 240 5
imp 13769 13770
all 13771
spec 46 127 1361
spec 13772 17 13773
spec 13768 246 13774
+ 10691 142
= 13776 1
= 485 1
+ 10229 127
+ 10691 127
= 13779 13780
= 429 241
imp 13782 89
all 13783
imp 13784 89
= 239 486
imp 13786 89
all 13787
imp 13788 89
+ 557 127
= 13790 485
+ 10229 142
= 13792 485
imp 13793 219
imp 13791 13794
imp 13789 13795
= 2422 1100
imp 13797 89
all 13798
imp 13799 89
+ 1222 142
= 13801 376
* 486 1
+ 13803 240
= 13804 376
imp 13805 219
imp 13802 13806
imp 13800 13807
all 13808
= 5218 2457
imp 13810 89
all 13811
imp 13812 89
+ 2423 240
= 13814 491
* 1100 1
+ 13816 17
= 13817 491
imp 13818 219
imp 13815 13819
imp 13813 13820
all 13821
all 13822
= 239 3831
imp 13824 89
all 13825
imp 13826 89
+ 2458 127
= 13828 540
* 2457 1
+ 13830 17
= 13831 540
imp 13832 219
imp 13829 13833
imp 13827 13834
all 13835
all 13836
all 13837
= 247 1154
= 250 1154
imp 13840 219
imp 13839 13841
imp 245 13842
all 13843
all 13844
all 13845
all 13846
spec 259 240 1361
spec 13847 142 13848
spec 13838 17 13849
spec 13823 127 13850
spec 13809 1 13851
spec 13796 5 13852
mp 13785 13853 1361
mp 251 13854 1361
mp 248 13855 1361
mp 123 2088 13856
= 2422 486
imp 13858 89
all 13859
imp 13860 89
= 13776 485
= 13779 485
imp 13863 712
imp 13862 13864
imp 13861 13865
= 5218 1100
imp 13867 89
all 13868
imp 13869 89
+ 1222 240
= 13871 376
+ 13803 142
= 13873 376
imp 13874 219
imp 13872 13875
imp 13870 13876
all 13877
= 4910 2457
imp 13879 89
all 13880
imp 13881 89
+ 2423 485
= 13883 491
imp 13884 13819
imp 13882 13885
all 13886
all 13887
spec 13838 127 13849
spec 13888 17 13889
spec 13878 5 13890
spec 13866 1 13891
mp 245 13892 1361
mp 248 13893 1361
mp 251 13894 1361
mp 219 13857 13895
subst 1757 5 1 13896 1759
subst 1138 1 5 13897 1849
refl 13393
law 13899
subst 13781 5 1 13898 13900
= 1 13790
refl 250
law 13903
subst 13902 250 240 1361 13904
subst 13778 250 13393 13901 13905
subst 13777 240 13393 13906 1361
mp 13765 13775 13907
mp 12432 1361 13908
intro 13909
gen 13910
mp 13764 1361 13911
intro 13912
dne 13913
mp 37 1361 13914
intro 13915
gen 13916
mp 270 1361 13917
intro 13918
dne 13919
intro 13920
mp 283 1361 1361
intro 13922
intro 13923
mp 285 1361 13924
intro 13925
dne 13926
mp 283 13921 13927
intro 13928
mp 285 1361 13470
intro 13930
dne 13931
mp 278 13929 13932
intro 13933
mp 286 13934 1361
intro 13935
mp 271 1361 1361
intro 13937
intro 13938
mp 273 1361 13939
intro 13940
dne 13941
mp 271 13936 13942
intro 13943
mp 265 1361 1361
intro 13945
intro 13946
mp 273 1361 13947
intro 13948
dne 13949
mp 265 13944 13950
intro 13951
mp 274 13952 1361
intro 13953
intro 13954
gen 13955
gen 13956
gen 13957
gen 13958
mp 292 13762 13959
intro 13960
s 13776
+ 13962 1
= 13963 13776
imp 13964 89
all 13965
imp 13966 89
spec 196 247 1361
+ 13790 1
= 13969 13776
imp 13970 89
all 13971
imp 13972 89
= 13963 13790
imp 13974 89
all 13975
imp 13976 89
+ 13036 240
s 13978
+ 13979 1
* 486 17
+ 13981 142
= 13980 13982
imp 13983 89
all 13984
imp 13985 89
+ 13982 1
= 13987 5
imp 13988 89
all 13989
imp 13990 89
= 13980 5
imp 13992 89
all 13993
imp 13994 89
imp 13991 13995
imp 13986 13996
* 1100 142
+ 13998 485
s 13999
+ 14000 1
= 14001 17
imp 14002 89
all 14003
imp 14004 89
= 14001 5
imp 14006 89
all 14007
imp 14008 89
imp 123 14009
imp 14005 14010
all 14011
s 247
spec 140 14013 1361
spec 14012 250 14014
spec 13997 247 14015
+ 10691 241
+ 14017 1
= 14018 13790
imp 14019 89
all 14020
imp 14021 89
= 13963 14017
imp 14023 89
all 14024
imp 14025 89
+ 13036 486
= 13980 14027
imp 14028 89
all 14029
imp 14030 89
+ 14027 1
= 14032 5
imp 14033 89
all 14034
imp 14035 89
imp 14036 13995
imp 14031 14037
spec 14012 13429 14014
spec 14038 250 14039
+ 10691 238
+ 14041 1
= 14042 14017
imp 14043 89
all 14044
imp 14045 89
= 13963 14041
imp 14047 89
all 14048
imp 14049 89
+ 13036 241
= 13980 14051
imp 14052 89
all 14053
imp 14054 89
+ 14051 1
= 14056 5
imp 14057 89
all 14058
imp 14059 89
imp 14060 13995
imp 14055 14061
+ 246 261
spec 14012 14063 14014
spec 14062 13429 14064
= 14013 14063
= 13962 1
imp 14067 13995
spec 125 14013 1361
spec 14068 14063 14069
= 1 14041
addS 246 127
law 14072
refl 14063
law 14074
subst 14071 14063 14013 14073 14075
mp 14066 14070 14076
mp 14050 14065 14077
+ 10691 1
= 14079 10691
imp 14080 89
all 14081
imp 14082 89
+ 13036 1
= 14084 13036
imp 14085 89
all 14086
imp 14087 89
= 2422 5
imp 14089 89
all 14090
imp 14091 89
+ 13036 5
= 14056 14093
imp 14094 89
all 14095
imp 14096 89
imp 14092 14097
imp 14088 14098
+ 13998 1
= 14100 13998
imp 14101 89
all 14102
imp 14103 89
+ 13998 17
+ 14105 1
+ 13998 5
= 14106 14107
imp 14108 89
all 14109
imp 14110 89
imp 123 14111
imp 14104 14112
all 14113
+ 5024 1
= 14115 127
imp 14116 89
all 14117
imp 14118 89
+ 5024 17
+ 14120 1
= 14121 150
imp 14122 89
all 14123
imp 14124 89
imp 123 14125
imp 14119 14126
all 14127
all 14128
spec 159 246 1361
spec 14129 246 14130
spec 14114 261 14131
spec 14099 238 14132
spec 107 246 1361
mp 14083 14133 14134
mp 245 14135 1361
mp 14046 14078 14136
mp 14026 14040 14137
+ 557 1
= 14139 13790
imp 14140 89
all 14141
imp 14142 89
= 14018 557
imp 14144 89
all 14145
imp 14146 89
= 14032 13981
imp 14148 89
all 14149
imp 14150 89
+ 13981 1
= 14152 5
imp 14153 89
all 14154
imp 14155 89
imp 14156 14036
imp 14151 14157
+ 13998 1100
+ 14159 1
= 14160 17
imp 14161 89
all 14162
imp 14163 89
= 14160 5
imp 14165 89
all 14166
imp 14167 89
imp 123 14168
imp 14164 14169
all 14170
spec 140 13429 1361
spec 14171 249 14172
spec 14158 250 14173
* 241 183
+ 14175 1
= 14176 557
imp 14177 89
all 14178
imp 14179 89
= 14018 14175
imp 14181 89
all 14182
imp 14183 89
* 486 261
= 14032 14185
imp 14186 89
all 14187
imp 14188 89
+ 14185 1
= 14190 5
imp 14191 89
all 14192
imp 14193 89
imp 14194 14036
imp 14189 14195
spec 14171 13425 14172
spec 14196 249 14197
= 13429 13425
= 14017 1
imp 14200 14036
spec 125 13429 1361
spec 14201 13425 14202
= 1 14175
mulS 238 5
law 14205
refl 13425
law 14207
subst 14204 13425 13429 14206 14208
mp 14199 14203 14209
mp 14184 14198 14210
= 14190 1222
imp 14212 89
all 14213
imp 14214 89
imp 3537 14215
imp 13035 14216
= 4910 1100
imp 14218 89
all 14219
imp 14220 89
* 1100 17
+ 14222 1
= 14223 2423
imp 14224 89
all 14225
imp 14226 89
imp 123 14227
imp 14221 14228
all 14229
= 4923 127
imp 14231 89
all 14232
imp 14233 89
* 2457 17
+ 14235 1
= 14236 163
imp 14237 89
all 14238
imp 14239 89
imp 123 14240
imp 14234 14241
all 14242
all 14243
spec 172 238 1361
spec 14244 238 14245
spec 14230 6 14246
spec 14217 1 14247
mp 13031 14248 13074
mp 201 14249 1361
mp 14180 14211 14250
mp 14147 14174 14251
= 250 250
spec 14141 17 1361
mp 14253 14254 13904
intro 14255
mp 14143 14252 14256
mp 14022 14138 14257
mp 13977 14016 14258
= 250 247
= 13790 1
imp 14261 13991
spec 125 250 1361
spec 14262 247 14263
= 1 13776
refl 247
law 14266
subst 14265 247 240 1361 14267
subst 14261 240 247 14268 1361
mp 14260 14264 14269
mp 13973 14259 14270
mp 13967 13968 14271
intro 14272
imp 219 89
spec 236 1 1361
spec 235 5 14275
mp 14274 14276 1361
mp 201 14273 14277
intro 14278
dne 14279
intro 14280
intro 14281
intro 14282
gen 14283
gen 14284
gen 14285
gen 14286
gen 14287
gen 14288
mp 260 13961 14289
intro 14290
imp 1138 89
spec 224 5 9323
imp 720 712
spec 221 5 1361
spec 14294 1 14295
mp 215 14296 1361
mp 219 14293 14297
subst 1138 1 5 1361 1849
mp 119 2747 14299
mp 123 1361 14300
intro 14301
mp 14292 14298 14302
intro 14303
gen 14304
gen 14305
mp 237 14291 14306
intro 14307
spec 6162 1 6163
spec 3539 5 14309
spec 4806 1 4807
mp 123 14311 1361
mp 202 14312 1361
mp 201 14310 14313
mp 219 14314 1361
mp 6144 6145 14315
intro 14316
dne 14317
intro 14318
intro 14319
gen 14320
gen 14321
mp 230 14308 14322
intro 14323
mp 207 11601 1361
= 239 127
imp 14326 89
all 14327
imp 14328 89
spec 14327 1 1361
+ 238 5
= 14331 1
= 1 148
refl 150
law 14334
subst 14333 150 17 1361 14335
subst 7297 17 150 14336 7304
= 14331 143
+ 51 3363
+ 127 208
+ 142 6
= 1 14341
= 14341 1
+ 142 7646
= 14344 1
+ 51 3302
= 14346 356
spec 3598 1 3599
refl 3278
law 14349
subst 14347 128 3363 14348 14350
spec 3606 1 3612
subst 14345 3278 14339 14351 14352
= 14341 143
refl 14340
law 14355
subst 14354 208 356 10101 14356
subst 14343 3277 14339 14353 14357
subst 14342 14340 14339 14358 14356
+ 3339 1
+ 3275 5
= 14361 1
+ 3275 1
= 14363 3605
spec 9493 127 9494
spec 14364 1 14365
subst 14362 3278 14339 14351 14366
= 14331 13
refl 429
law 14369
subst 14368 261 3339 8487 14370
subst 14332 14360 14339 14367 14371
subst 14332 14339 14340 14359 14372
subst 14338 208 5 10840 14373
subst 14332 150 17 14337 14374
mp 3530 14330 14375
intro 14376
mp 14329 1361 14377
intro 14378
gen 14379
mp 211 14325 14380
intro 14381
dne 14382
mp 3533 1361 14383
intro 14384
= 127 128
= 1 3371
refl 2734
law 14388
subst 14387 2734 17 2885 14389
subst 14386 0 1 2126 14390
subst 12634 25 5 1361 14391
mp 37 1361 14392
intro 14393
dne 14394
mp 3533 1361 14395
intro 14396
mp 207 14385 14397
intro 14398
dne 14399
mp 3533 1361 14400
intro 14401
gen 14402
mp 122 1361 14403
intro 14404
dne 14405
intro 14406
intro 14407
gen 14408
gen 14409
mp 226 14324 14410
intro 14411
imp 201 89
= 8 183
imp 14414 89
all 14415
imp 14416 89
imp 14413 14417
all 14418
imp 221 14419
all 14420
imp 112 89
imp 14422 11633
all 14423
ind 221
mp 112 1361 2209
intro 14426
dne 14427
intro 14428
gen 14429
mp 14424 14425 14430
= 25 261
imp 14432 89
all 14433
imp 14434 89
spec 189 17 3578
imp 11695 757
spec 14437 1 1361
= 239 6
imp 14439 89
all 14440
imp 14441 89
imp 921 14442
spec 190 17 1361
spec 14443 1 14444
mp 136 14445 1361
subst 6159 208 5 10840 14446
mp 3533 1361 14447
intro 14448
mp 720 14438 14449
mp 712 14436 14450
subst 11691 208 5 10840 14451
mp 14435 1361 14452
intro 14453
gen 14454
mp 211 14325 14455
intro 14456
dne 14457
mp 14417 1361 14458
intro 14459
spec 112 6 1361
subst 11616 0 1 2126 14461
mp 14417 1361 14462
intro 14463
mp 207 14460 14464
intro 14465
dne 14466
intro 14467
gen 14468
intro 14469
gen 14470
mp 14421 14431 14471
mp 222 14412 14472
intro 14473
= 208 0
imp 14475 89
= 6 208
imp 14477 89
all 14478
imp 14479 89
imp 14476 14480
imp 213 14481
all 14482
= 0 0
imp 14484 89
= 0 208
imp 14486 89
all 14487
imp 14488 89
imp 14485 14489
ind 213
mp 14484 1361 2212
intro 14492
dne 14493
intro 14494
mp 14490 14491 14495
spec 14478 1 1361
mp 3544 14497 3550
intro 14498
intro 14499
intro 14500
gen 14501
mp 14483 14496 14502
mp 214 14474 14503
intro 14504
mp 201 14310 1361
spec 124 5 2892
subst 1757 5 1 1361 1759
mp 1138 14507 14508
mp 219 14506 14509
mp 6144 6145 14510
intro 14511
intro 14512
gen 14513
gen 14514
mp 205 14505 14515
intro 14516
nz 1
law 14518
+ 5 208
= 14520 2890
+ 1 6
= 14522 10087
= 6 0
imp 14523 14524
+ 1 183
= 14526 13
= 183 5
imp 14527 14528
all 14529
spec 46 208 1361
spec 14530 0 14531
spec 14525 5 14532
+ 17 6
= 14534 1
subst 10041 5 2890 2899 1361
+ 17 7646
= 14537 1
+ 17 356
= 14539 10050
spec 7731 51 7732
spec 14540 1 14541
subst 14538 8953 10038 10048 14542
= 14534 25
refl 14520
law 14545
subst 14544 208 356 10101 14546
subst 14535 8952 10038 14543 14547
subst 14535 10038 7 10077 14548
subst 14535 7 2890 14536 14549
mp 14521 14533 14550
mp 14475 14519 14551
mp 89 1361 14552
intro 14553
gen 14554
mp 194 1361 14555
intro 14556
dne 14557
intro 14558
gen 14559
mp 197 14517 14560
intro 14561
spec 11977 1 1361
+ 261 5
= 14564 208
= 1 150
refl 25
law 14567
subst 14566 25 5 1361 14568
subst 1757 5 25 14569 1759
= 14564 1
+ 51 42
s 25
s 150
= 1 14574
= 14574 1
+ 42 51
+ 5 127
+ 14578 51
= 14579 1
+ 1 3337
spec 8954 17 8956
+ 1 3362
+ 5 3367
= 14584 8
refl 14583
law 14586
subst 14585 3362 3337 3366 14587
+ 14578 1
= 14589 7729
spec 22 17 7429
spec 14590 51 14591
subst 14580 14583 14581 14588 14592
subst 14580 14581 14572 14582 14593
s 42
= 1 14579
+ 42 0
s 14597
+ 14578 0
s 14599
= 14600 208
add0 42
law 14602
refl 14598
law 14604
subst 14601 14597 42 14603 14605
addS 42 0
law 14607
subst 14580 14598 14595 14606 14608
refl 14577
law 14610
subst 14596 14577 14595 14609 14611
= 14574 208
spec 3364 1 3365
refl 14573
law 14615
subst 14613 25 42 14614 14616
subst 14576 14595 14577 14612 14617
subst 14576 14577 14572 14594 14618
subst 14575 14573 14572 14619 14616
+ 3339 5
= 14621 1
+ 51 150
= 14623 356
refl 10050
law 14625
subst 14624 25 42 14614 14626
= 14360 3278
spec 9493 17 9494
spec 14628 1 14629
subst 14622 10050 14572 14627 14630
= 14564 13
refl 184
law 14633
subst 14632 183 3337 3383 14634
subst 14571 10049 14572 14631 14635
subst 14571 14572 14573 14620 14636
subst 14565 25 5 14570 14637
mp 185 14563 14638
intro 14639
mp 11979 1361 14640
intro 14641
gen 14642
mp 122 1361 14643
intro 14644
dne 14645
intro 14646
gen 14647
gen 14648
mp 191 14562 14649
intro 14650
spec 145 1 1361
+ 128 5
= 14653 18
= 3303 128
= 3302 127
imp 14655 14656
= 5594 8
= 2405 5
imp 14658 14659
all 14660
spec 40 128 1361
spec 14661 17 14662
spec 14657 5 14663
+ 3302 17
= 14665 1
+ 1 14578
+ 148 5
= 1 14668
= 14668 1
+ 3265 5
= 14671 1
+ 5 3363
spec 32 127 7747
+ 17 3302
= 14675 25
refl 7729
law 14677
subst 14676 128 3363 14348 14678
+ 3265 1
+ 17 143
= 14680 14681
spec 7386 127 7387
spec 14682 1 14683
subst 14672 7729 14673 14679 14684
subst 14672 14673 14667 14674 14685
= 14668 13
spec 3598 5 3599
refl 174
law 14689
subst 14687 150 14578 14688 14690
subst 14670 14589 14667 14686 14691
subst 14669 174 14667 14692 14690
+ 3363 5
+ 5 142
+ 14695 17
= 14696 1
+ 1 150
+ 5 148
= 14699 8
refl 14698
law 14701
subst 14700 150 14578 14688 14702
+ 14695 1
= 14704 3281
spec 22 127 7429
spec 14705 5 14706
subst 14697 14698 14667 14703 14707
= 14665 42
refl 14653
law 14710
subst 14709 128 3363 14348 14711
subst 14666 14694 14667 14708 14712
subst 14666 14667 174 14693 14713
subst 14666 174 18 1361 14714
mp 14654 14664 14715
mp 129 14652 14716
intro 14717
mp 147 1361 14718
intro 14719
gen 14720
mp 177 1361 14721
intro 14722
dne 14723
intro 14724
gen 14725
gen 14726
gen 14727
mp 182 14651 14728
intro 14729
* 240 127
+ 14731 1
= 14732 161
imp 14733 89
all 14734
imp 14735 89
* 485 142
+ 14737 1
= 14738 14731
imp 14739 89
all 14740
imp 14741 89
+ 8104 7975
+ 14731 14743
= 14744 161
spec 14740 14743 1361
+ 8129 64
+ 14737 14747
= 14748 8610
= 1 3447
refl 841
law 14751
subst 14750 841 142 1361 14752
subst 6801 142 841 14753 6803
* 3447 5
+ 8129 14755
+ 14737 14756
* 3447 1
= 14757 14758
= 1 3302
refl 128
law 14761
subst 14760 128 17 1361 14762
subst 7297 17 128 14763 7304
= 14757 1
+ 8104 8238
+ 7310 14766
+ 64 14767
* 841 128
* 3447 3302
= 1 14770
= 14770 1
+ 5 240
* 14773 3363
+ 17 485
* 14775 14695
= 14776 1
+ 64 8104
+ 7310 8238
+ 14778 14779
+ 8128 8129
* 142 485
+ 7329 14782
+ 14781 14783
= 14784 1
+ 8104 14779
+ 64 14786
+ 8129 14783
+ 8128 14788
= 14789 8147
+ 8129 7356
+ 7329 9478
= 14791 14792
spec 10510 7310 10511
spec 14793 8238 14794
refl 14787
law 14796
subst 14790 14786 14767 14795 14797
+ 14781 1
+ 8128 9478
= 14799 14800
spec 8258 8104 8259
spec 14801 14779 14802
subst 14785 14787 14768 14798 14803
* 5 3363
* 240 3363
+ 14805 14806
* 17 14695
* 485 14695
+ 14808 14809
= 14810 1
+ 14778 14806
+ 14781 14809
= 14813 14799
= 14809 1
+ 7643 14731
+ 7948 14737
= 14817 1
+ 7310 14731
+ 7329 14737
= 14820 7356
spec 7955 127 7956
refl 14819
law 14823
subst 14821 14731 8238 14822 14824
+ 1 14737
= 14817 14826
refl 14816
law 14828
subst 14827 7643 7310 7957 14829
subst 14818 14819 14779 14825 14830
* 485 8
+ 7948 7954
= 14832 14833
* 376 8
* 376 5
+ 14836 10654
= 14835 14837
all 14838
spec 74 240 1361
spec 14839 1 14840
spec 14834 127 14841
subst 14815 14816 14779 14831 14842
refl 14812
law 14844
subst 14814 14806 14779 14843 14845
+ 1 14809
= 14810 14847
= 14808 1
+ 59 8104
+ 69 8129
= 14851 10347
refl 14850
law 14853
subst 14852 59 64 9538 14854
spec 7497 1 7498
spec 72 127 14856
subst 14849 14850 14778 14855 14857
refl 14807
law 14859
subst 14848 14805 14778 14858 14860
subst 14811 14812 14780 14846 14861
* 14775 1
+ 70 7954
= 14863 14864
* 150 1
+ 686 59
= 14866 14867
all 14868
spec 80 5 1361
spec 14869 240 14870
spec 14865 3363 14871
subst 14777 14807 14780 14862 14872
subst 14777 14780 14768 14804 14873
* 14773 128
* 14775 3302
= 14876 14863
refl 14875
law 14878
subst 14877 128 3363 14348 14879
* 1 3302
= 14770 14881
spec 7590 5 7591
refl 14769
law 14884
subst 14882 841 14773 14883 14885
subst 14772 14875 14774 14880 14886
subst 14772 14774 14768 14874 14887
subst 14771 14769 14768 14888 14885
+ 7310 8104
+ 64 14890
+ 8238 14891
+ 7329 8129
+ 8128 14893
+ 14782 14894
= 14895 1
+ 8238 14890
+ 64 14897
+ 14782 14893
+ 8128 14899
= 14900 8147
= 14899 1
+ 8238 8104
+ 7310 14903
+ 14782 8129
+ 7329 14905
= 14906 7356
+ 14782 1
+ 1 14782
= 14908 14909
spec 15 8238 1361
spec 14910 8104 14911
refl 14904
law 14913
subst 14907 14903 14766 14912 14914
+ 14782 7356
+ 7329 14908
= 14916 14917
* 240 376
+ 14919 8
+ 14919 1
+ 5 14921
= 14920 14922
all 14923
spec 34 8238 1361
spec 14924 7310 14925
spec 14918 8104 14926
subst 14902 14904 14767 14915 14927
refl 14898
law 14929
subst 14901 14897 14767 14928 14930
+ 14782 8147
+ 8128 14908
= 14932 14933
spec 14924 64 14925
spec 14934 14890 14935
subst 14896 14898 14768 14931 14936
* 841 1
+ 8104 14938
+ 8238 14939
+ 14782 14756
= 14941 14908
= 14756 1
+ 64 7310
+ 8104 14944
+ 8128 7329
+ 8129 14946
= 14947 1
+ 8104 7310
+ 64 14949
+ 8129 7329
+ 8128 14951
= 14952 8147
spec 10348 7310 10349
refl 14950
law 14955
subst 14953 14949 14890 14954 14956
+ 8129 8147
= 14958 14800
spec 10510 64 10511
spec 14959 7310 14960
subst 14948 14950 14891 14957 14961
= 14756 9478
= 14755 1
* 14773 1
* 14775 5
= 14966 1
+ 59 7643
+ 69 7948
= 14969 1
+ 64 7643
+ 8128 7948
= 14972 8147
refl 14971
law 14974
subst 14973 7643 7310 7957 14975
= 14969 7961
refl 14968
law 14978
subst 14977 59 64 9538 14979
subst 14970 14971 14944 14976 14980
spec 14865 1 14871
subst 14967 14968 14944 14981 14982
= 14755 64
refl 14938
law 14985
subst 14984 841 14773 14883 14986
subst 14964 14965 14944 14983 14987
refl 14939
law 14989
subst 14963 14938 14944 14988 14990
subst 14943 14945 14891 14962 14991
refl 14940
law 14993
subst 14942 14939 14891 14992 14994
+ 1 14756
= 14757 14996
+ 14731 14939
refl 14998
law 14999
subst 14997 14731 8238 14822 15000
subst 14765 14940 14892 14995 15001
subst 14765 14892 14768 14937 15002
subst 14765 14768 14769 14889 15003
subst 14759 128 17 14764 15004
subst 14749 841 142 14754 15005
mp 14745 14746 15006
intro 15007
mp 14742 1361 15008
intro 15009
gen 15010
mp 131 1361 15011
intro 15012
dne 15013
mp 14736 1361 15014
intro 15015
gen 15016
mp 146 1361 15017
intro 15018
dne 15019
intro 15020
intro 15021
gen 15022
gen 15023
gen 15024
gen 15025
mp 173 14730 15026
intro 15027
+ 3267 1
= 15029 148
imp 15030 89
all 15031
imp 15032 89
+ 1171 1
= 15034 3267
imp 15035 89
all 15036
imp 15037 89
+ 3267 8
= 15039 148
spec 15036 8 1361
+ 1171 18
= 15042 3363
= 15042 3448
= 15042 1
+ 5 3272
+ 1 15046
+ 841 128
+ 3447 3302
= 1 15049
= 15049 1
+ 14773 3363
+ 14775 14695
= 15053 1
+ 1 3272
+ 5 15055
spec 32 3272 7747
+ 240 3363
+ 5 15058
+ 485 14695
+ 17 15060
= 15061 25
= 15060 1
+ 1 3267
+ 5 1171
= 15065 8
spec 7590 127 7591
refl 15064
law 15068
subst 15066 3267 3272 15067 15069
+ 376 8
+ 5 3457
= 15071 15072
all 15073
spec 34 240 1361
spec 15074 1 15075
spec 3354 127 15076
subst 15063 15064 15055 15070 15077
refl 15059
law 15079
subst 15062 15058 15055 15078 15080
+ 14775 1
+ 17 3352
= 15082 15083
spec 7386 240 7387
spec 15084 3363 15085
subst 15054 15059 15056 15081 15086
subst 15054 15056 15047 15057 15087
+ 14773 128
+ 14775 3302
= 15090 15082
refl 15089
law 15092
subst 15091 128 3363 14348 15093
+ 1 3302
= 15049 15095
refl 15048
law 15097
subst 15096 841 14773 14883 15098
subst 15051 15089 15052 15094 15099
subst 15051 15052 15047 15088 15100
subst 15050 15048 15047 15101 15098
+ 3272 13
+ 142 485
+ 15104 7438
= 15105 1
+ 1 14773
+ 127 15107
+ 5 14775
+ 142 15109
= 15110 1
+ 127 14773
+ 1 15112
+ 142 14775
+ 5 15114
= 15115 8
+ 142 25
= 15117 14681
spec 3610 5 3611
spec 15118 240 15119
refl 15113
law 15121
subst 15116 15112 15046 15120 15122
spec 3282 14773 7891
subst 15111 15113 15047 15123 15124
+ 240 13
+ 127 15126
+ 485 7438
+ 142 15128
= 15129 143
= 15128 1
+ 1 841
+ 5 3447
= 15133 8
refl 15132
law 15135
subst 15134 841 14773 14883 15136
spec 3354 5 15076
subst 15131 15132 15107 15137 15138
refl 15127
law 15140
subst 15130 15126 15107 15139 15141
+ 15104 1
+ 142 3352
= 15143 15144
+ 841 1
= 15146 3607
all 15147
spec 23 127 1361
spec 15148 240 15149
spec 15145 13 15150
subst 15106 15127 15108 15142 15151
subst 15106 15108 15047 15125 15152
+ 3272 8
+ 15104 18
= 15155 15143
refl 15154
law 15157
subst 15156 8 13 7689 15158
+ 1 18
= 15042 15160
refl 15039
law 15162
subst 15161 3267 3272 15067 15163
subst 15045 15154 15103 15159 15164
subst 15045 15103 15047 15153 15165
subst 15045 15047 15048 15102 15166
subst 15044 128 17 14764 15167
subst 15043 841 142 14754 15168
mp 15040 15041 15169
intro 15170
mp 15038 1361 15171
intro 15172
gen 15173
mp 131 1361 15174
intro 15175
dne 15176
mp 15033 1361 15177
intro 15178
gen 15179
mp 146 1361 15180
intro 15181
dne 15182
intro 15183
intro 15184
gen 15185
gen 15186
gen 15187
gen 15188
mp 160 15028 15189
intro 15190
= 3280 17
spec 11889 8 1361
+ 240 18
= 15194 1
= 15194 13
= 1 2405
subst 15197 3302 127 1361 5728
refl 127
law 15199
subst 9279 127 3302 15198 15200
+ 1 14695
+ 2405 5
= 1 15203
= 15203 1
+ 5896 5
= 15206 1
+ 5 3597
spec 32 142 7747
+ 17 841
= 15210 25
spec 3293 1 3294
refl 3281
law 15213
subst 15211 143 3597 15212 15214
+ 5896 1
+ 17 2180
= 15216 15217
spec 7386 142 7387
spec 15218 1 15219
subst 15207 3281 15208 15215 15220
subst 15207 15208 15202 15209 15221
= 15203 13
spec 3293 5 3294
refl 3303
law 15225
subst 15223 3302 14695 15224 15226
subst 15205 14704 15202 15222 15227
subst 15204 3303 15202 15228 15226
+ 142 13
+ 240 7438
= 15231 1
+ 5 2405
= 15233 8
refl 15095
law 15235
subst 15234 3302 14695 15224 15236
spec 3355 1 3356
spec 3609 5 15238
subst 15232 15095 15202 15237 15239
= 15194 2180
refl 3280
law 15242
subst 15241 8 13 7689 15243
subst 15195 15230 15202 15240 15244
subst 15195 15202 3303 15229 15245
subst 15196 3302 127 15201 15246
subst 15195 128 17 14764 15247
mp 15192 15193 15248
intro 15249
mp 11891 1361 15250
intro 15251
gen 15252
mp 131 1361 15253
intro 15254
dne 15255
mp 2969 1361 15256
intro 15257
gen 15258
mp 131 1361 15259
intro 15260
dne 15261
intro 15262
intro 15263
gen 15264
gen 15265
gen 15266
mp 141 15191 15267
intro 15268
= 2890 1
spec 121 0 1361
= 2734 1
subst 15272 5 1 1361 2896
mp 15270 15271 15273
intro 15274
intro 15275
gen 15276
gen 15277
mp 126 15269 15278
intro 15279
= 10082 208
spec 115 51 1361
subst 1136 208 356 10101 3550
subst 10086 356 208 15283 10084
mp 15281 15282 15284
intro 15285
gen 15286
mp 118 15280 15287
intro 15288
spec 110 1 1361
spec 3 1 1361
mp 3 15290 15291
intro 15292
gen 15293
mp 113 15289 15294
intro 15295
= 10087 1
spec 105 0 1361
mp 15297 15298 10091
intro 15299
gen 15300
mp 108 15296 15301
intro 15302
* 1 0
= 15304 0
spec 100 0 1361
mul0 1
law 15307
mp 15305 15306 15308
intro 15309
gen 15310
mp 103 15303 15311
intro 15312
spec 95 1 1361
mp 56 15314 8034
intro 15315
gen 15316
mp 98 15313 15317
intro 15318
spec 90 51 1361
mp 53 15320 7542
intro 15321
gen 15322
mp 93 15319 15323
intro 15324
* 69 208
* 5 208
* 17 15327
= 15326 15328
imp 84 15329
all 15330
* 59 0
* 5 15304
= 15332 15333
ind 84
* 69 0
= 15336 1
* 5 0
= 2226 70
= 1 15338
refl 15304
law 15341
subst 15340 15304 0 15308 15342
refl 15338
law 15344
subst 15339 0 15304 15343 15345
= 1 2226
mul0 5
law 15348
subst 15347 15338 0 15349 15345
subst 2203 15338 15333 15346 15350
mul0 59
law 15352
subst 15337 0 15333 15351 15353
mp 15334 15335 15354
* 742 6
= 15356 1
+ 82 69
* 742 5
+ 15359 742
= 15360 1
+ 83 69
+ 10762 742
= 15363 1
+ 59 5
* 17 15365
+ 69 17
* 127 15367
= 15368 686
* 17 6
= 1 15370
mulS 5 1
law 15372
refl 15327
law 15374
subst 15371 15327 15365 15373 15375
refl 15366
law 15377
subst 15369 15365 15327 15376 15378
= 1 15368
+ 69 1
* 127 15381
+ 10762 686
= 15382 15383
spec 8324 59 8325
spec 15384 5 15385
subst 15380 15366 15362 15386 15378
subst 15364 15366 15328 15379 15387
= 15360 9843
refl 15358
law 15390
subst 15389 82 83 1361 15391
subst 15361 15362 15328 15388 15392
mulS 69 1
law 15394
subst 15357 15358 15328 15393 15395
intro 15396
gen 15397
mp 15331 15355 15398
gen 15399
gen 15400
mp 87 15325 15401
intro 15402
* 1200 5
= 15404 1
* 1 18
* 5 1200
= 15407 1
+ 9446 64
+ 8104 8128
= 15410 1
+ 70 64
+ 163 8128
= 15413 2161
spec 66 1 1361
spec 65 5 15415
refl 15412
law 15417
subst 15414 64 59 15416 15418
+ 1 8128
= 15410 15420
spec 65 17 15415
refl 15409
law 15423
subst 15421 9446 70 15422 15424
subst 15411 15412 77 15419 15425
* 5 128
+ 8104 59
= 15427 15428
spec 73 17 7534
spec 15429 5 15430
subst 15408 15409 77 15426 15431
* 1200 1
* 1 1200
= 15433 15434
spec 66 18 1361
spec 15435 1 15436
subst 15405 15406 77 15432 15437
gen 15438
gen 15439
gen 15440
mp 81 15403 15441
intro 15442
* 17 14520
* 17 208
+ 69 15445
= 15444 15446
imp 72 15447
all 15448
* 5 10087
+ 59 15338
= 15450 15451
ind 72
* 17 2890
= 15454 1
= 69 1
+ 59 0
+ 69 0
= 15458 15381
refl 15457
law 15460
subst 15459 0 15338 15350 15461
= 1 15458
add0 59
law 15464
subst 15463 15457 59 15465 15461
subst 15456 15457 15451 15462 15466
= 15454 70
refl 15450
law 15469
subst 15468 10087 1 10091 15470
subst 15455 59 15451 15467 15471
mp 15452 15453 15472
* 127 14534
= 15474 1
* 17 9
s 18
* 127 15477
= 15478 1
+ 68 17
* 127 18
+ 15481 127
= 15482 1
+ 71 17
+ 742 163
+ 15485 127
= 15486 1
+ 70 17
+ 69 15488
+ 163 127
+ 742 15490
+ 742 1
= 15491 15492
* 127 6
= 1 15494
mulS 17 1
law 15496
refl 15445
law 15498
subst 15495 15445 15488 15497 15499
refl 15489
law 15501
subst 15493 15488 15445 15500 15502
+ 15485 1
+ 742 2161
= 15504 15505
+ 8099 5
+ 15507 1
+ 8099 8
= 15508 15509
all 15510
spec 23 69 1361
spec 15511 70 15512
spec 15506 17 15513
subst 15487 15489 15446 15503 15514
= 15482 3363
refl 15480
law 15517
subst 15516 68 71 1361 15518
subst 15483 15484 15446 15515 15519
mulS 17 8
law 15521
subst 15479 15480 15446 15520 15522
= 15474 686
addS 5 1
law 15525
refl 15444
law 15527
subst 15524 14520 9 15526 15528
subst 15475 15476 15446 15523 15529
intro 15530
gen 15531
mp 15449 15473 15532
gen 15533
gen 15534
mp 75 15443 15535
intro 15536
= 15327 13172
imp 65 15538
all 15539
= 15304 48
ind 65
= 15338 1
subst 2146 48 0 2144 2148
subst 15543 0 48 15544 15308
mp 15541 15542 15545
= 15370 1
= 15367 1
+ 64 5
* 6 17
= 1 15550
spec 62 1 1361
spec 61 5 15552
refl 13172
law 15554
subst 15551 13172 15549 15553 15555
= 15367 42
refl 15365
law 15558
subst 15557 59 64 1361 15559
subst 15548 15549 13172 15556 15560
subst 15547 15365 13172 15561 15373
intro 15562
gen 15563
mp 15540 15546 15564
gen 15565
mp 67 15537 15566
intro 15567
* 6 208
+ 15327 208
= 15569 15570
imp 61 15571
all 15572
+ 15304 0
= 13313 15574
ind 61
= 13317 1
+ 15338 0
= 1 15578
add0 15304
law 15580
refl 15574
law 15582
subst 15579 15574 15304 15581 15583
subst 2203 15304 15574 15584 15343
subst 15577 0 15574 15585 13321
mp 15575 15576 15586
* 183 6
= 15588 1
+ 10312 183
= 15590 1
+ 60 6
+ 69 5
+ 15593 183
= 15594 1
+ 60 5
s 15596
+ 15593 17
s 15598
= 15599 1
+ 15365 1
s 15601
+ 15367 5
s 15603
= 15604 1
+ 15365 208
+ 15367 6
= 15607 14522
refl 15606
law 15609
subst 15608 15365 15327 15376 15610
= 1 15607
addS 15365 1
law 15613
subst 15612 15606 15602 15614 15610
subst 15605 15606 15570 15611 15615
= 15599 208
+ 15593 1
+ 15381 5
= 15618 15619
+ 824 1
+ 15492 5
= 15621 15622
all 15623
spec 29 59 1361
spec 15624 1 15625
spec 15620 5 15626
refl 15597
law 15628
subst 15617 15596 15601 15627 15629
subst 15600 15602 15570 15616 15630
addS 60 5
law 15632
subst 15595 15597 15570 15631 15633
= 15590 14526
subst 15635 58 60 1361 13441
subst 15591 15592 15570 15634 15636
mulS 6 1
law 15638
subst 15589 13439 15570 15637 15639
intro 15640
gen 15641
mp 15573 15587 15642
gen 15643
mp 63 15568 15644
intro 15645
* 51 208
= 15647 208
imp 56 15648
all 15649
= 12122 0
ind 56
mp 15651 15652 12202
* 51 6
= 15654 1
+ 55 51
+ 357 51
= 15657 1
+ 55 0
s 15659
+ 357 0
s 15661
= 15662 1
s 55
= 358 208
refl 15664
law 15666
subst 15665 55 1 1361 15667
= 15662 208
add0 55
law 15670
refl 15660
law 15672
subst 15669 15659 55 15671 15673
subst 15663 15664 208 15668 15674
addS 55 0
law 15676
subst 15658 15660 208 15675 15677
mulS 51 1
law 15679
subst 15655 15656 208 15678 15680
intro 15681
gen 15682
mp 15650 15653 15683
mp 57 15646 15684
intro 15685
= 7480 1
+ 15304 1
+ 15338 5
= 15689 1
= 15689 13
refl 15688
law 15692
subst 15691 15304 0 15308 15693
subst 15690 2 1 15291 15694
mulS 1 0
law 15696
subst 15687 15688 1 15695 15697
gen 15698
mp 54 15686 15699
intro 15700
* 0 208
= 15702 0
imp 49 15703
all 15704
* 0 0
= 15706 0
ind 49
mul0 0
law 15709
mp 15707 15708 15710
* 0 6
= 15712 1
+ 48 0
+ 2145 0
= 15715 1
add0 48
law 15717
subst 15716 48 0 1361 15718
mulS 0 1
law 15720
subst 15713 15714 0 15719 15721
intro 15722
gen 15723
mp 15705 15711 15724
mp 50 15701 15725
intro 15726
= 128 25
imp 15728 12432
= 143 8
= 142 5
imp 15730 15731
all 15732
spec 40 17 1361
spec 15733 5 15734
spec 15729 1 15735
= 150 1
= 14578 1
spec 14 5 10083
subst 15738 13 8 15739 1361
subst 15737 42 8 15740 14614
mp 36 15736 15741
intro 15742
gen 15743
gen 15744
gen 15745
mp 47 15727 15746
intro 15747
+ 17 208
= 15749 14520
imp 15750 37
imp 38 15751
all 15752
= 2890 10087
imp 15754 119
ind 38
subst 15272 10087 1 10091 1361
subst 2084 2890 1 15757 2899
intro 15758
mp 15755 15756 15759
= 14573 9
inj 25 8
law 15762
+ 127 6
= 15764 1
subst 15765 14520 9 15526 1361
= 1 15764
addS 17 1
law 15768
refl 15749
law 15770
subst 15767 15749 14573 15769 15771
subst 14576 15749 9 15766 15772
mp 15761 15763 15773
mp 36 1361 15774
intro 15775
intro 15776
gen 15777
mp 15753 15760 15778
gen 15779
gen 15780
mp 41 15748 15781
intro 15782
+ 127 18
= 15784 1
+ 1200 5
= 15786 1
+ 7438 1
+ 3587 1
= 15789 8174
spec 7386 17 7387
spec 15790 1 15791
= 15786 13
spec 3364 5 3365
refl 19
law 15795
subst 15793 18 7438 15794 15796
subst 15787 15788 31 15792 15797
= 1 15786
+ 1200 1
= 15800 8173
spec 3305 5 3306
spec 15801 1 15802
subst 15799 19 20 15803 15796
subst 15785 19 31 15798 15804
gen 15805
gen 15806
gen 15807
mp 35 15783 15808
intro 15809
+ 17 13
+ 150 17
= 1 15812
spec 3305 1 3306
spec 7385 5 15814
refl 26
law 15816
subst 15813 26 15811 15815 15817
= 15784 128
refl 20
law 15820
subst 15819 8 13 7689 15821
subst 15785 15811 26 15818 15822
subst 15787 20 26 15823 15803
gen 15824
gen 15825
gen 15826
mp 30 15810 15827
intro 15828
+ 18 208
+ 17 14520
= 15830 15831
imp 21 15832
all 15833
+ 8 0
+ 5 10087
= 15835 15836
ind 21
+ 18 0
= 15839 1
= 18 25
refl 10087
law 15842
subst 2891 10087 1 10091 15843
refl 8
law 15845
subst 15841 1 10087 15844 15846
add0 8
law 15848
subst 15840 8 15836 15847 15849
mp 15837 15838 15850
+ 1200 6
= 15852 1
s 19
s 15786
= 15855 1
s 20
s 15784
= 15858 1
+ 17 9
+ 127 15477
= 15861 128
= 1 14534
subst 15863 14520 9 15526 14546
refl 15860
law 15865
subst 15862 9 14520 15864 15866
= 1 15861
addS 17 8
law 15869
subst 15868 15860 15857 15870 15866
subst 15859 15860 15831 15867 15871
= 15855 208
refl 15854
law 15874
subst 15873 19 20 1361 15875
subst 15856 15857 15831 15872 15876
addS 18 1
law 15878
subst 15853 15854 15831 15877 15879
intro 15880
gen 15881
mp 15834 15851 15882
gen 15883
gen 15884
mp 24 15829 15885
intro 15886
= 14520 10033
imp 14 15888
all 15889
= 10087 2
ind 14
+ 0 5
= 1 15893
refl 2
law 15895
subst 15894 2 1 15291 15896
subst 15270 1 2 15897 10091
mp 15891 15892 15898
= 15477 1
s 13
= 1 10036
spec 11 1 1361
spec 10 5 15903
subst 15902 10033 15901 15904 10103
= 15477 208
refl 9
law 15907
subst 15906 8 13 1361 15908
subst 15900 15901 10033 15905 15909
subst 14535 9 10033 15910 15526
intro 15911
gen 15912
mp 15890 15899 15913
gen 15914
mp 16 15887 15915
intro 15916
+ 6 208
s 14520
= 15918 15919
imp 10 15920
all 15921
+ 208 0
= 15923 10088
ind 10
+ 6 0
= 15926 1
subst 14477 1 10087 15844 3550
add0 208
law 15929
subst 15927 208 10088 15928 15930
mp 15924 15925 15931
+ 183 6
= 15933 1
s 7
s 10039
= 15936 1
s 9
s 15477
= 15939 208
refl 15938
law 15941
subst 15940 9 14520 15864 15942
= 15936 208
refl 15935
law 15945
subst 15944 7 9 1361 15946
subst 15937 15938 15919 15943 15947
addS 6 1
law 15949
subst 15934 15935 15919 15948 15950
intro 15951
gen 15952
mp 15922 15932 15953
gen 15954
mp 12 15917 15955
intro 15956
+ 0 208
= 15958 208
imp 3 15959
all 15960
= 12219 0
ind 3
mp 15962 15963 12221
+ 0 6
= 15965 1
s 2
s 15893
= 15968 208
refl 15967
law 15970
subst 15969 2 1 1361 15971
addS 0 1
law 15973
subst 15966 15967 208 15972 15974
intro 15975
gen 15976
mp 15961 15964 15977
mp 4 15957 15978"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 7 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))))) :=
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
