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
v n6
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
v n7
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
s 31
+ 102 2
s 38
* 104 4
s 105
= 103 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 31
= 12 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
imp 119 8
imp 101 120
imp 121 8
imp 122 8
imp 21 123
imp 124 8
imp 125 8
all 126
imp 127 8
imp 128 8
all 129
imp 130 8
imp 131 8
all 132
imp 133 8
all 134"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
= 169 0
imp 232 89
all 233
imp 234 89
* 168 112
s 236
= 7 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 5
= 127 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
v n6
= 59 251
imp 252 89
all 253
imp 254 89
= 59 112
imp 256 89
all 257
imp 258 89
= 1 51
imp 259 260
imp 255 261
all 262
s 6
+ 264 1
s 168
* 266 112
s 267
= 265 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 6
= 127 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
imp 263 281
imp 263 89
= 7 268
imp 284 89
all 285
imp 286 89
+ 273 5
= 127 288
imp 289 89
all 290
imp 291 89
imp 292 89
imp 287 293
imp 294 89
imp 283 295
imp 296 89
imp 282 297
imp 298 89
imp 250 299
imp 235 300
all 301
all 302
imp 231 89
imp 303 304
imp 305 89
imp 306 89
imp 231 307
imp 308 89
imp 309 89
all 310
imp 311 89
imp 312 89
all 313
imp 314 89
all 315
= 216 6
imp 317 89
all 318
imp 319 89
all 320
= 216 17
imp 322 89
all 323
imp 324 89
= 216 5
imp 326 89
all 327
imp 328 89
= 216 69
imp 330 89
all 331
imp 332 89
imp 329 333
imp 325 334
all 335
all 336
* 112 1
= 338 17
imp 339 89
all 340
imp 341 89
= 338 69
imp 343 89
all 344
imp 345 89
imp 342 346
all 347
all 348
all 349
imp 173 108
all 351
all 352
= 25 69
imp 354 89
all 355
imp 356 89
imp 329 357
all 358
all 359
= 8 112
imp 361 89
all 362
imp 363 89
= 59 17
imp 365 89
all 366
imp 367 89
imp 364 368
imp 329 369
all 370
imp 121 89
imp 371 372
imp 373 89
imp 374 89
imp 329 375
imp 376 89
imp 377 89
all 378
imp 379 89
all 380
all 381
s 112
= 7 383
imp 384 89
all 385
imp 386 89
* 383 1
+ 388 5
= 389 17
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 396 89
all 397
imp 398 89
all 399
all 400
* 237 1
+ 402 5
= 403 127
imp 404 89
all 405
imp 406 89
imp 407 89
imp 241 408
imp 409 89
imp 410 250
all 411
all 412
all 413
all 414
imp 250 89
all 416
imp 417 89
all 418
all 419
all 420
imp 329 197
all 422
* 5 5
* 5 424
s 425
= 58 426
imp 427 89
all 428
imp 429 89
imp 329 430
all 431
* 112 17
* 433 59
* 148 70
= 434 435
all 436
all 437
all 438
all 439
= 216 127
imp 441 89
all 442
imp 443 89
= 8 127
imp 445 89
all 446
imp 447 89
v n5
= 59 449
imp 450 89
all 451
imp 452 89
imp 448 453
imp 329 454
all 455
= 25 112
imp 457 89
all 458
imp 459 89
= 7 17
imp 461 89
all 462
imp 463 89
* 168 449
s 465
* 466 5
* 383 449
s 468
* 469 1
s 470
= 467 471
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 464 478
imp 460 479
imp 456 480
imp 444 481
all 482
all 483
all 484
all 485
s 70
* 5 487
+ 488 1
* 17 489
s 490
s 69
* 492 487
= 491 493
all 494
all 495
all 496
imp 204 259
imp 329 498
all 499
= 7 112
imp 501 89
all 502
imp 503 89
* 6 127
s 505
* 506 1
* 383 127
s 508
* 509 17
s 510
= 507 511
imp 512 89
all 513
imp 514 89
imp 504 515
all 516
imp 517 89
all 518
imp 519 89
imp 500 520
imp 325 521
all 522
all 523
s 388
+ 433 5
* 525 526
+ 17 527
* 1 526
+ 529 17
* 530 383
+ 531 5
= 528 532
all 533
all 534
all 535
all 536
= 169 509
imp 538 89
all 539
imp 540 89
* 1 509
+ 542 17
= 449 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
* 509 1
= 551 5
imp 552 89
all 553
imp 554 89
+ 449 5
= 556 543
imp 557 89
all 558
imp 559 89
imp 560 89
imp 541 561
imp 562 89
imp 555 563
imp 550 564
all 565
all 566
all 567
all 568
all 569
= 216 112
imp 571 89
all 572
imp 573 89
= 59 127
imp 575 89
all 576
imp 577 89
imp 364 578
imp 329 579
all 580
= 5 543
imp 582 89
all 583
imp 584 89
imp 585 89
imp 541 586
imp 587 89
= 169 449
imp 589 89
all 590
imp 591 89
* 168 251
s 593
= 7 594
imp 595 89
all 596
imp 597 89
v n7
* 1 594
+ 600 5
= 599 601
imp 602 89
all 603
imp 604 89
imp 605 89
imp 598 606
imp 607 89
= 112 601
imp 609 89
all 610
imp 611 89
imp 612 89
imp 598 613
imp 614 89
imp 608 615
imp 592 616
all 617
all 618
imp 619 89
imp 588 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 364 625
imp 581 626
imp 574 627
all 628
all 629
all 630
all 631
imp 250 448
all 633
all 634
all 635
all 636
imp 200 464
all 638
all 639
s 127
+ 641 1
s 449
= 642 643
imp 644 89
all 645
imp 646 89
* 641 5
+ 648 112
= 649 449
* 641 1
+ 651 17
= 652 449
imp 653 204
imp 650 654
imp 647 655
all 656
all 657
all 658
all 659
all 660
all 661
= 169 383
imp 663 89
all 664
imp 665 89
+ 388 17
= 667 127
imp 668 89
all 669
imp 670 89
imp 671 89
imp 666 672
imp 673 89
= 389 127
imp 675 89
all 676
imp 677 89
imp 678 89
imp 387 679
imp 680 89
imp 681 104
imp 674 682
all 683
all 684
all 685
all 686
imp 250 410
all 688
all 689
all 690
all 691
= 7 509
imp 693 89
all 694
imp 695 89
+ 542 5
= 449 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 696 702
imp 703 89
imp 704 104
imp 550 705
all 706
all 707
all 708
all 709
all 710
= 128 5
imp 712 89
all 713
imp 714 89
* 168 127
s 716
= 7 717
imp 718 89
all 719
imp 720 89
* 1 717
+ 722 5
= 112 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 721 728
imp 729 89
imp 608 730
imp 592 731
all 732
all 733
imp 734 89
all 735
imp 736 89
imp 715 737
imp 371 738
imp 329 739
all 740
all 741
all 742
all 743
+ 383 1
s 648
= 745 746
imp 747 89
all 748
imp 749 89
* 1 746
+ 751 112
= 17 752
imp 753 89
all 754
imp 755 89
imp 756 89
imp 750 757
imp 758 89
= 169 251
imp 760 89
all 761
imp 762 89
* 168 599
s 764
= 7 765
imp 766 89
all 767
imp 768 89
v n8
* 1 765
+ 771 5
= 770 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 769 777
imp 778 89
imp 779 250
imp 763 780
all 781
all 782
imp 783 89
imp 759 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 89
all 790
imp 791 89
all 792
all 793
all 794
all 795
* 168 770
s 797
= 7 798
imp 799 89
all 800
imp 801 89
v n9
* 1 798
+ 804 5
= 803 805
imp 806 89
all 807
imp 808 89
imp 809 89
imp 802 810
imp 811 89
imp 812 608
imp 592 813
all 814
all 815
= 169 112
imp 817 89
all 818
imp 819 89
= 449 723
imp 821 89
all 822
imp 823 89
imp 824 89
imp 721 825
imp 826 89
imp 827 608
imp 820 828
imp 816 829
all 830
all 831
all 832
all 833
all 834
all 835
all 836
= 59 770
imp 838 89
all 839
imp 840 89
imp 841 261
all 842
imp 843 281
imp 843 89
imp 845 295
imp 846 89
imp 844 847
imp 848 89
imp 250 849
imp 763 850
all 851
all 852
imp 759 89
imp 853 854
imp 855 89
imp 856 89
imp 231 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 578 261
all 866
imp 867 89
s 251
= 169 869
imp 870 89
all 871
imp 872 89
imp 873 850
all 874
all 875
s 641
* 877 5
s 878
= 745 879
imp 880 89
all 881
imp 882 89
* 1 879
+ 884 112
= 17 885
imp 886 89
all 887
imp 888 89
imp 889 89
imp 883 890
imp 891 89
imp 892 89
imp 876 893
imp 894 89
imp 895 89
imp 231 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 868 904
imp 865 905
all 906
all 907
all 908
s 383
+ 910 1
= 911 879
imp 912 89
all 913
imp 914 89
+ 884 383
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 876 924
imp 925 89
imp 926 89
imp 231 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 867 935
imp 865 936
all 937
all 938
all 939
imp 865 89
all 941
imp 942 89
all 943
all 944
hyp
spec 944 1 946
spec 943 1 947
gen 948
intro 949
imp 904 89
all 951
imp 952 89
imp 943 953
all 954
= 59 599
imp 956 89
all 957
imp 958 89
imp 959 261
all 960
imp 961 281
imp 961 89
imp 963 295
imp 964 89
imp 962 965
imp 966 89
imp 250 967
imp 235 968
all 969
all 970
= 745 218
imp 972 89
all 973
imp 974 89
+ 223 112
= 17 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 975 981
imp 982 89
imp 983 89
imp 971 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
ind 943
spec 996 0 946
spec 315 1 946
mp 315 1000 1001
intro 1002
mp 998 999 1003
s 599
= 169 1005
imp 1006 89
all 1007
imp 1008 89
= 59 803
imp 1010 89
all 1011
imp 1012 89
imp 1013 261
all 1014
imp 1015 281
imp 1015 89
imp 1017 295
imp 1018 89
imp 1016 1019
imp 1020 89
imp 250 1021
imp 1009 1022
all 1023
all 1024
s 643
* 1026 5
s 1027
= 745 1028
imp 1029 89
all 1030
imp 1031 89
* 1 1028
+ 1033 112
= 17 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
imp 1041 89
imp 1025 1042
imp 1043 89
imp 1044 89
imp 231 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
spec 1054 1 946
= 169 599
imp 1058 89
all 1059
imp 1060 89
imp 1061 1022
all 1062
all 1063
* 643 5
s 1065
= 745 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 112
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1079 89
imp 1064 1080
imp 1081 89
imp 1082 89
imp 231 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 578 260
imp 453 1092
all 1093
imp 1094 89
imp 1095 1053
imp 1091 1096
v n10
= 59 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 261
all 1103
imp 1104 281
imp 1104 89
imp 1106 295
imp 1107 89
imp 1105 1108
imp 1109 89
imp 250 1110
imp 763 1111
all 1112
all 1113
imp 1114 854
imp 1115 89
imp 1116 89
imp 231 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 873 1111
all 1126
all 1127
imp 1128 893
imp 1129 89
imp 1130 89
imp 231 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 283 1139
imp 1125 1140
all 1141
spec 908 17 946
spec 1142 5 1143
spec 1097 1 1144
mp 865 1145 946
mp 868 1146 946
mp 904 1057 1147
intro 1148
mp 1056 946 1149
intro 1150
spec 1054 193 946
= 911 1028
imp 1153 89
all 1154
imp 1155 89
+ 1033 383
= 17 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1156 1162
imp 1163 89
imp 1164 89
imp 1025 1165
imp 1166 89
imp 1167 89
imp 231 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1094 1176
imp 1091 1177
imp 1128 924
imp 1179 89
imp 1180 89
imp 231 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
imp 263 1189
imp 1125 1190
all 1191
spec 939 17 946
spec 1192 5 1193
spec 1178 1 1194
mp 865 1195 946
mp 867 1196 946
mp 935 1152 1197
intro 1198
mp 1056 946 1199
intro 1200
mp 868 1151 1201
intro 1202
dne 1203
mp 1056 946 1204
intro 1205
gen 1206
mp 942 946 1207
intro 1208
dne 1209
intro 1210
gen 1211
mp 955 1004 1212
gen 1213
mp 945 950 1214
intro 1215
+ 877 1
= 1217 1028
imp 1218 89
all 1219
imp 1220 89
+ 1033 641
= 17 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
imp 1221 1227
imp 1228 89
imp 1229 89
imp 1025 1230
imp 1231 89
imp 1232 89
imp 231 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
s 770
= 169 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 1111
all 1247
all 1248
+ 1026 1
s 869
* 1251 5
s 1252
= 1250 1253
imp 1254 89
all 1255
imp 1256 89
* 1 1253
+ 1258 643
= 17 1259
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
imp 1257 1264
imp 1265 89
imp 1266 89
imp 1249 1267
imp 1268 89
imp 1269 89
imp 231 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
= 7 466
imp 1279 89
all 1280
imp 1281 89
* 1 466
+ 1283 5
= 251 1284
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1282 1289
imp 1290 89
imp 1291 250
imp 1246 1292
all 1293
all 1294
imp 1295 89
imp 1266 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
s 1005
* 1304 5
s 1305
= 745 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 112
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
s 803
= 169 1320
imp 1321 89
all 1322
imp 1323 89
imp 608 250
imp 1324 1325
all 1326
all 1327
imp 1328 89
imp 1319 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
= 803 772
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 769 1342
imp 1343 89
imp 1344 250
imp 763 1345
all 1346
all 1347
imp 1348 89
imp 759 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
all 1357
all 1358
spec 795 5 946
spec 1359 1 1360
spec 793 383 1361
spec 1337 168 1362
v n11
= 59 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 261
all 1369
imp 1370 281
imp 1370 89
imp 1372 295
imp 1373 89
imp 1371 1374
imp 1375 89
imp 250 1376
imp 1324 1377
all 1378
all 1379
+ 1251 1
= 1381 1306
imp 1382 89
all 1383
imp 1384 89
+ 1311 869
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 1393 89
imp 1380 1394
imp 1395 89
imp 1396 89
imp 231 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
s 1098
= 169 1406
imp 1407 89
all 1408
imp 1409 89
v n12
= 59 1411
imp 1412 89
all 1413
imp 1414 89
imp 1415 261
all 1416
imp 1417 281
imp 1417 89
imp 1419 295
imp 1420 89
imp 1418 1421
imp 1422 89
imp 250 1423
imp 1410 1424
all 1425
all 1426
+ 1304 1
s 1242
* 1429 5
s 1430
= 1428 1431
imp 1432 89
all 1433
imp 1434 89
* 1 1431
+ 1436 1005
= 17 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1435 1442
imp 1443 89
imp 1444 89
imp 1427 1445
imp 1446 89
imp 1447 89
imp 231 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 959 260
imp 841 1457
all 1458
imp 1459 1266
imp 1459 89
+ 643 1
= 1462 1253
imp 1463 89
all 1464
imp 1465 89
+ 1258 449
= 17 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1466 1472
imp 1473 89
imp 1461 1474
imp 1475 89
imp 1460 1476
imp 1477 89
= 112 224
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 222 1483
imp 1484 89
= 449 243
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 241 1490
imp 1491 89
= 449 274
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 272 1497
imp 1498 89
imp 1370 1499
= 449 288
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 287 1505
imp 1506 89
imp 1372 1507
imp 1508 89
imp 1500 1509
imp 1510 89
imp 1492 1511
imp 1324 1512
all 1513
all 1514
= 112 1386
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1385 1520
imp 1521 89
imp 1522 89
imp 1515 1523
imp 1524 89
imp 1525 89
imp 1485 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
spec 1454 5 946
spec 1529 1 946
* 51 112
s 1534
= 216 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 0
= 127 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
= 216 869
imp 1549 89
all 1550
imp 1551 89
= 216 1005
imp 1553 89
all 1554
imp 1555 89
* 51 127
s 1557
= 7 1558
imp 1559 89
all 1560
imp 1561 89
* 1 1558
+ 1563 5
= 449 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1562 1569
imp 1570 89
* 51 17
s 1572
= 7 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 5
= 112 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1571 1586
imp 1556 1587
spec 1294 0 946
spec 1588 0 1589
spec 320 449 946
mp 1552 1590 1591
mp 1548 1592 946
mp 231 946 1593
= 5 599
imp 1595 89
= 169 770
imp 1597 89
all 1598
imp 1599 89
* 266 449
s 1601
= 265 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 6
= 251 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
+ 266 1
= 1616 1242
imp 1617 89
all 1618
imp 1619 89
= 911 1320
imp 1621 89
all 1622
imp 1623 89
* 910 251
s 1625
= 7 1626
imp 1627 89
all 1628
imp 1629 89
* 1 1626
+ 1631 5
= 599 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1630 1637
imp 1638 89
* 910 127
s 1640
= 7 1641
imp 1642 89
all 1643
imp 1644 89
* 1 1641
+ 1646 5
= 449 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 1645 1652
imp 1653 89
imp 1639 1654
imp 1624 1655
imp 779 1291
imp 1410 1657
all 1658
spec 1659 6 946
spec 1656 193 1660
= 745 5
imp 1662 89
all 1663
imp 1664 89
= 911 6
imp 1666 89
all 1667
imp 1668 89
imp 1665 1669
spec 175 6 946
spec 1670 599 1671
mp 1600 1672 946
mp 1620 1661 1673
imp 1104 1615
= 7 1602
imp 1676 89
all 1677
imp 1678 89
+ 1607 5
= 251 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
imp 1106 1687
imp 1688 89
imp 1675 1689
= 745 803
imp 1691 89
all 1692
imp 1693 89
* 383 251
s 1695
= 7 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 5
= 599 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
imp 1368 1092
all 1710
= 265 1626
imp 1712 89
all 1713
imp 1714 89
+ 1631 6
= 599 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 1711 1723
imp 1711 89
imp 1725 1639
imp 1726 89
imp 1724 1727
imp 1728 89
imp 1709 1729
imp 1694 1730
= 169 1098
imp 1732 89
all 1733
imp 1734 89
* 266 599
s 1736
= 265 1737
imp 1738 89
all 1739
imp 1740 89
* 1 1737
+ 1742 6
= 770 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1741 1748
imp 1749 89
imp 1417 1750
= 7 1737
imp 1752 89
all 1753
imp 1754 89
+ 1742 5
= 770 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1419 1763
imp 1764 89
imp 1751 1765
imp 1766 89
imp 779 1767
imp 1735 1768
all 1769
spec 1770 5 946
spec 1731 1 1771
mp 1600 1772 946
all 1659
s 1364
= 169 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 813
all 1780
all 1781
= 745 1320
imp 1783 89
all 1784
imp 1785 89
imp 704 1709
imp 1786 1787
imp 1782 1788
s 1411
= 169 1790
imp 1791 89
all 1792
imp 1793 89
* 168 803
s 1795
= 7 1796
imp 1797 89
all 1798
imp 1799 89
* 1 1796
+ 1801 5
= 1098 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1800 1807
imp 1808 89
imp 1809 779
imp 1794 1810
all 1811
all 1812
imp 1291 779
imp 1410 1814
imp 1813 1815
all 1816
* 168 1098
s 1818
= 7 1819
imp 1820 89
all 1821
imp 1822 89
* 1 1819
+ 1824 5
= 1364 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
imp 1823 1830
imp 1831 89
imp 1832 812
imp 592 1833
all 1834
all 1835
imp 608 812
imp 820 1837
imp 1836 1838
all 1839
all 1840
* 168 1364
s 1842
= 7 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 5
= 1411 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
= 1098 601
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 598 1861
imp 1862 89
imp 1856 1863
imp 592 1864
all 1865
all 1866
= 770 723
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 721 1872
imp 1873 89
imp 1874 1809
imp 820 1875
imp 1867 1876
all 1877
all 1878
all 1879
* 168 1411
s 1881
= 7 1882
imp 1883 89
all 1884
imp 1885 89
v n13
* 1 1882
+ 1888 5
= 1887 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1886 1894
imp 1895 89
imp 1896 608
imp 592 1897
all 1898
all 1899
imp 827 1832
imp 820 1901
imp 1900 1902
all 1903
all 1904
all 1905
all 1906
v n14
= 1908 805
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 802 1913
imp 1914 89
imp 1915 608
imp 592 1916
all 1917
all 1918
= 1411 601
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 598 1924
imp 1925 89
imp 827 1926
imp 820 1927
imp 1919 1928
all 1929
all 1930
all 1931
all 1932
all 1933
spec 836 449 946
spec 1934 127 1935
spec 1907 112 1936
spec 1880 17 1937
spec 1841 1005 1938
spec 1817 5 1939
spec 1789 1 1940
mp 1774 1941 946
mp 1246 1942 946
mp 250 1943 946
mp 1291 1773 1944
mp 1675 946 946
intro 1946
intro 1947
mp 1690 1945 1948
intro 1949
dne 1950
mp 1104 1951 946
mp 1615 1674 1952
intro 1953
mp 1105 946 1954
spec 1656 1 1660
mp 1620 1956 1673
mp 1688 946 946
intro 1958
intro 1959
mp 1690 1945 1960
intro 1961
dne 1962
mp 1106 1963 946
mp 1687 1957 1964
intro 1965
mp 1107 1955 1966
intro 1967
intro 1968
= 25 770
imp 1970 89
all 1971
imp 1972 89
= 17 1
imp 1974 89
imp 1975 1665
imp 121 1976
spec 210 5 946
spec 1977 599 1978
= 745 6
imp 1980 89
all 1981
imp 1982 89
imp 1983 121
spec 352 5 946
spec 1984 599 1985
mp 1246 1986 946
mp 1973 1979 1987
mp 1596 1988 946
mp 1600 1969 1989
mp 1110 946 1990
intro 1991
imp 368 260
imp 1368 1993
all 1994
* 264 127
s 1996
= 1616 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 168
= 449 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 1995 2010
imp 1995 89
= 169 1997
imp 2013 89
all 2014
imp 2015 89
+ 2002 17
= 449 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 2012 2024
imp 2025 89
imp 2011 2026
imp 2027 89
= 1 17
refl 5
law 2030
subst 2029 5 599 946 2031
imp 1102 260
imp 1368 2033
all 2034
s 1320
* 2036 127
s 2037
= 265 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 6
= 449 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2035 2051
imp 2035 89
= 7 2038
imp 2054 89
all 2055
imp 2056 89
+ 2043 5
= 449 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 2053 2065
imp 2066 89
imp 2052 2067
imp 2068 89
* 1242 112
s 2070
= 7 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 5
= 127 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
+ 1005 1
= 2085 2071
imp 2086 89
all 2087
imp 2088 89
+ 2076 599
= 127 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
+ 1242 1
* 1320 127
s 2099
= 2098 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 770
= 449 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
= 7 2100
imp 2114 89
all 2115
imp 2116 89
+ 2105 5
= 449 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
= 599 1
imp 2125 2126
imp 2113 2127
* 1406 449
s 2129
= 169 2130
imp 2131 89
all 2132
imp 2133 89
* 1 2130
+ 2135 17
= 251 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2134 2141
imp 2142 89
= 7 2130
imp 2144 89
all 2145
imp 2146 89
+ 2135 5
= 251 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 104
imp 2143 2156
all 2157
= 169 1696
imp 2159 89
all 2160
imp 2161 89
+ 1701 17
= 599 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 1709 104
imp 2170 2171
all 2172
all 2173
= 770 543
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 541 2179
imp 2180 89
= 770 697
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 696 2186
imp 2187 89
imp 2188 104
imp 2181 2189
all 2190
all 2191
all 2192
spec 710 112 946
spec 2193 17 2194
spec 2174 599 2195
spec 2158 251 2196
spec 2128 1 2197
* 1242 449
s 2199
= 2085 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 599
= 251 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
= 2098 1242
imp 2214 89
all 2215
imp 2216 89
+ 1320 1
= 2218 1320
imp 2219 89
all 2220
imp 2221 89
* 1320 251
s 2223
= 7 2224
imp 2225 89
all 2226
imp 2227 89
* 1 2224
+ 2229 5
= 599 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2228 2235
imp 2236 89
imp 2237 2125
imp 2222 2238
spec 1659 599 946
spec 2239 251 2240
spec 92 1005 946
mp 2217 2241 2242
mp 2213 2243 946
mp 2097 2198 2244
= 169 506
imp 2246 89
all 2247
imp 2248 89
* 1 506
+ 2250 17
= 449 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
subst 2258 5 599 946 946
mp 2084 2245 2259
subst 2069 251 1 2260 946
subst 2028 599 5 2032 2261
mp 1110 946 2262
intro 2263
mp 1596 1992 2264
intro 2265
dne 2266
intro 2267
intro 2268
gen 2269
gen 2270
mp 1249 946 2271
mp 1266 2272 946
intro 2273
mp 1269 1594 2274
intro 2275
mp 1272 1533 2276
intro 2277
mp 1531 1532 2278
intro 2279
intro 2280
intro 946
mp 1460 946 2282
mp 1459 946 946
intro 2284
dne 2285
intro 2286
mp 1475 2283 2287
intro 2288
mp 1478 2281 2289
intro 2290
mp 1295 946 946
intro 2292
intro 2293
mp 1297 946 2294
intro 2295
dne 2296
mp 1295 2291 2297
intro 2298
mp 1266 946 946
intro 2300
intro 2301
mp 1297 946 2302
intro 2303
dne 2304
mp 1266 2299 2305
intro 2306
mp 1298 2307 946
mp 1456 946 2308
intro 2309
gen 2310
mp 1300 946 2311
intro 2312
dne 2313
mp 1405 946 2314
intro 2315
gen 2316
mp 1303 1363 2317
intro 2318
dne 2319
intro 2320
mp 759 946 946
intro 2322
intro 2323
mp 855 946 2324
intro 2325
dne 2326
mp 759 2321 2327
intro 2328
mp 853 946 946
intro 2330
intro 2331
mp 855 946 2332
intro 2333
dne 2334
mp 853 2329 2335
intro 2336
mp 856 946 946
intro 2338
intro 2339
mp 858 946 2340
intro 2341
dne 2342
mp 856 2337 2343
intro 2344
mp 231 946 946
intro 2346
intro 2347
mp 858 946 2348
intro 2349
dne 2350
mp 231 2345 2351
intro 2352
mp 859 2353 946
mp 1278 946 2354
intro 2355
gen 2356
mp 861 946 2357
intro 2358
dne 2359
mp 1241 946 2360
intro 2361
gen 2362
mp 864 946 2363
intro 2364
dne 2365
intro 2366
intro 2367
gen 2368
gen 2369
gen 2370
mp 940 1216 2371
intro 2372
= 642 1028
imp 2374 89
all 2375
imp 2376 89
+ 1033 127
= 17 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 2385 89
imp 1025 2386
imp 2387 89
imp 2388 89
imp 231 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 1474 89
imp 1249 2398
imp 2399 89
imp 2400 89
imp 231 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 1474 1296
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
spec 1337 17 1362
+ 869 1
= 2418 1306
imp 2419 89
all 2420
imp 2421 89
+ 1311 251
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 1380 2431
imp 2432 89
imp 2433 89
imp 231 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
= 2085 1431
imp 2443 89
all 2444
imp 2445 89
+ 1436 599
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
imp 1427 2455
imp 2456 89
imp 2457 89
imp 231 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
= 112 2423
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2422 2471
imp 2472 89
imp 2473 89
imp 1515 2474
imp 2475 89
imp 2476 89
imp 1485 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
spec 2464 5 946
spec 2480 1 946
mp 1474 2272 946
intro 2485
mp 2400 1594 2486
intro 2487
mp 2403 2484 2488
intro 2489
mp 2482 2483 2490
intro 2491
intro 2492
mp 1460 946 2287
mp 1475 2494 2282
intro 2495
mp 1478 2493 2496
intro 2497
mp 2410 946 2294
intro 2499
dne 2500
mp 1295 2498 2501
intro 2502
mp 1474 946 946
intro 2504
intro 2505
mp 2410 946 2506
intro 2507
dne 2508
mp 1474 2503 2509
intro 2510
mp 2411 2511 946
mp 2466 946 2512
intro 2513
gen 2514
mp 2413 946 2515
intro 2516
dne 2517
mp 2442 946 2518
intro 2519
gen 2520
mp 2416 2417 2521
intro 2522
dne 2523
intro 2524
mp 759 2525 2327
intro 2526
mp 853 2527 2335
intro 2528
mp 856 2529 2343
intro 2530
mp 231 2531 2351
intro 2532
mp 859 2533 946
mp 2409 946 2534
intro 2535
gen 2536
mp 861 946 2537
intro 2538
dne 2539
mp 2397 946 2540
intro 2541
gen 2542
mp 864 946 2543
intro 2544
dne 2545
intro 2546
intro 2547
gen 2548
gen 2549
gen 2550
mp 909 2373 2551
intro 2552
* 383 599
s 2554
= 7 2555
imp 2556 89
all 2557
imp 2558 89
* 1 2555
+ 2560 5
= 770 2561
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
imp 2559 2566
imp 2567 89
imp 2568 89
all 2569
imp 812 89
all 2571
imp 2572 89
= 1098 243
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 241 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
all 2583
spec 420 251 946
spec 2584 449 2585
spec 2573 5 2586
= 169 2555
imp 2588 89
all 2589
imp 2590 89
+ 2560 17
= 770 2592
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
imp 2591 2597
imp 2598 89
* 641 770
s 2600
= 7 2601
imp 2602 89
all 2603
imp 2604 89
* 1 2601
+ 2606 5
= 803 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2605 2612
imp 2613 89
= 169 469
imp 2615 89
all 2616
imp 2617 89
* 1 469
+ 2619 17
= 251 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
= 7 469
imp 2628 89
all 2629
imp 2630 89
+ 2619 5
= 251 2632
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
imp 2631 2637
imp 2638 89
* 641 251
s 2640
= 169 2641
imp 2642 89
all 2643
imp 2644 89
* 1 2641
+ 2646 17
= 599 2647
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
imp 2645 2652
imp 2653 89
= 7 2641
imp 2655 89
all 2656
imp 2657 89
+ 2646 5
= 599 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2658 2664
imp 2665 89
imp 2666 104
imp 2654 2667
* 643 599
s 2669
= 169 2670
imp 2671 89
all 2672
imp 2673 89
* 1 2670
+ 2675 17
= 770 2676
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 2674 2681
imp 2682 89
= 7 2670
imp 2684 89
all 2685
imp 2686 89
+ 2675 5
= 770 2688
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
imp 2687 2693
imp 2694 89
imp 2695 104
imp 2683 2696
all 2697
* 383 770
s 2699
= 169 2700
imp 2701 89
all 2702
imp 2703 89
* 1 2700
+ 2705 17
= 803 2706
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
imp 2704 2711
imp 2712 89
= 7 2700
imp 2714 89
all 2715
imp 2716 89
+ 2705 5
= 803 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2717 2723
imp 2724 89
imp 2725 104
imp 2713 2726
all 2727
all 2728
= 1098 543
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 541 2734
imp 2735 89
= 1098 697
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 696 2741
imp 2742 89
imp 2743 104
imp 2736 2744
all 2745
all 2746
all 2747
spec 710 449 946
spec 2748 127 2749
spec 2729 17 2750
spec 2698 1 2751
spec 2668 5 2752
= 745 127
imp 2754 89
all 2755
imp 2756 89
= 642 449
imp 2758 89
all 2759
imp 2760 89
imp 2614 2666
imp 2761 2762
imp 763 1810
all 2764
spec 2765 17 946
spec 2763 1 2766
mp 2757 2767 946
mp 2568 2768 946
mp 2639 2753 2769
mp 2627 2770 946
subst 2614 1 5 2771 946
mp 2599 946 2772
intro 2773
gen 2774
mp 2570 2587 2775
intro 2776
dne 2777
intro 2778
intro 2779
intro 2780
gen 2781
gen 2782
gen 2783
gen 2784
gen 2785
gen 2786
gen 2787
mp 837 2553 2788
intro 2789
imp 448 368
imp 329 2791
all 2792
+ 449 17
+ 2794 1
= 2795 5
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
imp 329 2803
imp 2804 89
imp 2805 89
all 2806
+ 251 112
+ 2808 1
= 2809 5
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 371 2814
imp 2815 89
imp 2816 89
imp 329 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
spec 381 113 946
spec 2822 5 2823
= 642 1066
imp 2825 89
all 2826
imp 2827 89
+ 1071 127
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 812 250
imp 1061 2837
all 2838
all 2839
imp 2840 89
imp 2836 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 779 730
imp 763 2850
all 2851
all 2852
imp 2853 89
all 2854
+ 449 1
= 2856 5
imp 2857 89
all 2858
imp 2859 89
= 8 449
imp 2861 89
all 2862
imp 2863 89
imp 2864 368
imp 329 2865
all 2866
+ 251 1
= 2868 5
imp 2869 89
all 2870
imp 2871 89
imp 812 730
imp 1061 2873
all 2874
all 2875
imp 2876 89
all 2877
imp 2878 89
imp 2872 2879
imp 2867 2880
imp 329 2881
+ 599 1
= 2883 5
imp 2884 89
all 2885
imp 2886 89
imp 1809 730
imp 592 2888
all 2889
all 2890
imp 2891 89
all 2892
imp 2893 89
imp 2887 2894
imp 371 2895
imp 329 2896
all 2897
+ 770 1
= 2899 5
imp 2900 89
all 2901
imp 2902 89
= 1364 601
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 598 2908
imp 2909 89
imp 2910 730
imp 592 2911
all 2912
all 2913
imp 2914 89
all 2915
imp 2916 89
imp 2903 2917
imp 371 2918
imp 329 2919
all 2920
all 2921
spec 743 127 946
spec 2922 112 2923
spec 2898 17 2924
spec 2882 1 2925
mp 329 2926 946
mp 2793 2927 946
= 2856 2794
imp 2929 89
all 2930
imp 2931 89
= 2868 2808
imp 2933 89
all 2934
imp 2935 89
imp 2813 2872
imp 2936 2937
= 2883 17
imp 2939 89
all 2940
imp 2941 89
imp 108 2887
imp 2942 2943
all 2944
+ 127 5
spec 125 127 946
spec 2945 2946 2947
spec 2938 1 2948
= 2946 2946
spec 2930 5 946
refl 2946
law 2952
mp 2950 2951 2953
intro 2954
mp 2932 2949 2955
mp 2799 2956 946
mp 2860 2928 2957
* 869 5
s 2959
= 1462 2960
imp 2961 89
all 2962
imp 2963 89
* 1 2960
+ 2965 449
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2964 2971
imp 2972 89
imp 1809 250
imp 1600 2974
all 2975
all 2976
imp 2977 89
imp 2973 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
* 643 112
s 2987
= 642 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 127
= 5 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
= 127 1284
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 1282 3006
imp 3007 89
= 112 1284
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 1282 3013
imp 3014 89
imp 3008 3015
imp 1061 3016
all 3017
all 3018
imp 3019 89
imp 3001 3020
imp 3021 89
imp 3022 89
all 3023
imp 2864 259
imp 329 3025
all 3026
= 8 251
imp 3028 89
all 3029
imp 3030 89
imp 3031 578
imp 329 3032
all 3033
* 869 127
s 3035
= 169 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 17
= 5 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
= 449 601
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 598 3054
imp 3055 89
imp 3056 615
imp 1600 3057
all 3058
all 3059
imp 3060 89
imp 3049 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 364 3066
imp 3034 3067
imp 574 3068
imp 364 453
imp 329 3070
all 3071
= 5 2620
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
imp 2618 3077
imp 3078 89
= 251 772
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 769 3084
imp 3085 89
= 112 772
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
imp 769 3091
imp 3092 89
imp 3086 3093
imp 592 3094
all 3095
all 3096
imp 3097 89
imp 3079 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 448 3103
imp 3072 3104
imp 444 3105
all 3106
spec 631 1 946
spec 630 5 3108
spec 3107 112 3109
spec 3069 17 3110
mp 325 3111 946
mp 3027 3112 946
= 2809 17
imp 3114 89
all 3115
imp 3116 89
= 113 2808
imp 3118 89
all 3119
imp 3120 89
+ 599 127
= 128 3122
imp 3123 89
all 3124
imp 3125 89
+ 3122 1
= 3127 5
imp 3128 89
all 3129
imp 3130 89
imp 3131 715
imp 3126 3132
= 2856 17
imp 3134 89
all 3135
imp 3136 89
imp 108 2860
imp 3137 3138
all 3139
spec 125 17 946
spec 3140 2794 3141
spec 3133 5 3142
+ 17 449
= 3144 2794
spec 3119 449 946
+ 1 112
= 113 3147
spec 15 17 946
spec 3148 449 3149
mp 3145 3146 3150
intro 3151
mp 3121 3143 3152
mp 3117 3153 946
mp 117 3113 3154
* 1005 5
s 3156
= 2418 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 251
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
= 169 803
imp 3171 89
all 3172
imp 3173 89
imp 1832 250
imp 3174 3175
all 3176
all 3177
imp 3178 89
imp 3170 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
spec 3185 1 946
imp 812 3015
imp 1061 3189
all 3190
all 3191
imp 3192 89
imp 3001 3193
imp 3194 89
spec 2981 17 946
mp 3001 946 946
= 745 770
imp 3198 89
all 3199
imp 3200 89
= 449 1702
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
imp 1700 3206
imp 3207 89
= 127 1702
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 1700 3213
imp 3214 89
imp 3208 3215
imp 3201 3216
= 449 772
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 769 3222
imp 3223 89
imp 3086 3224
imp 3174 3225
all 3226
spec 3227 5 946
spec 3217 1 3228
mp 1061 3229 946
* 383 803
s 3231
= 7 3232
imp 3233 89
all 3234
imp 3235 89
* 1 3232
+ 3237 5
= 1098 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3236 3243
imp 3244 89
imp 3245 3208
imp 3201 3246
imp 1832 3086
imp 3174 3248
all 3249
spec 3250 5 946
spec 3247 1 3251
mp 1061 3252 946
mp 812 3253 946
mp 3008 3230 3254
intro 3255
intro 3256
gen 3257
gen 3258
mp 3192 3197 3259
intro 3260
mp 3195 3196 3261
intro 3262
mp 2983 3188 3263
intro 3264
intro 3265
mp 3019 946 946
intro 3267
intro 3268
mp 3021 946 3269
intro 3270
dne 3271
mp 3019 3266 3272
intro 3273
intro 3197
intro 3275
mp 3021 946 3276
intro 3277
dne 3278
mp 3001 3274 3279
intro 3280
mp 3022 3281 946
mp 3187 946 3282
intro 3283
gen 3284
mp 3024 3155 3285
intro 3286
dne 3287
mp 2986 946 3288
intro 3289
gen 3290
mp 2855 2958 3291
intro 3292
dne 3293
intro 3294
mp 2799 946 946
intro 3296
intro 3297
mp 2801 946 3298
intro 3299
dne 3300
mp 2799 3295 3301
intro 3302
mp 2793 946 946
intro 3304
intro 3305
mp 2801 946 3306
intro 3307
dne 3308
mp 2793 3303 3309
intro 3310
mp 2802 946 946
intro 3312
intro 3313
mp 2804 946 3314
intro 3315
dne 3316
mp 2802 3311 3317
intro 3318
mp 329 946 946
intro 3320
intro 3321
mp 2804 946 3322
intro 3323
dne 3324
mp 329 3319 3325
intro 3326
mp 2805 3327 946
mp 2849 946 3328
intro 3329
gen 3330
mp 2807 2824 3331
intro 3332
dne 3333
gen 3334
gen 3335
gen 3336
gen 3337
mp 796 2790 3338
intro 3339
= 169 127
imp 3341 89
all 3342
imp 3343 89
imp 779 3015
imp 3344 3345
all 3346
all 3347
imp 3348 89
all 3349
imp 3350 89
imp 364 3351
all 3352
= 25 17
imp 3354 89
all 3355
imp 3356 89
spec 3352 5 946
spec 92 5 946
mp 3357 3358 3359
intro 3360
= 169 641
imp 3362 89
all 3363
imp 3364 89
imp 3365 3345
all 3366
all 3367
imp 3368 89
all 3369
imp 3370 89
imp 504 3371
imp 3352 3372
all 3373
= 2 17
imp 3375 89
all 3376
imp 3377 89
imp 235 731
all 3379
all 3380
imp 3381 89
all 3382
imp 3383 89
imp 3378 3384
ind 3352
= 0 243
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 241 3391
imp 3392 89
imp 1291 3393
imp 235 3394
all 3395
all 3396
spec 3382 0 946
= 169 17
imp 3399 89
all 3400
imp 3401 89
spec 181 5 946
= 745 0
imp 3404 89
all 3405
imp 3406 89
imp 97 1665
imp 3407 3408
= 642 17
imp 3410 89
all 3411
imp 3412 89
= 642 5
imp 3414 89
all 3415
imp 3416 89
imp 108 3417
imp 3413 3418
all 3419
spec 125 6 946
spec 3420 0 3421
spec 3409 5 3422
mp 235 3423 946
spec 97 5 946
mp 3378 3424 3425
mp 3402 3403 3426
intro 3427
dne 3428
intro 3429
intro 3430
gen 3431
gen 3432
mp 3397 3398 3433
intro 3434
intro 3435
mp 3385 3386 3436
mp 364 946 946
= 169 643
imp 3439 89
all 3440
imp 3441 89
imp 812 615
imp 3442 3443
all 3444
all 3445
imp 3446 89
all 3447
imp 3448 89
imp 1709 89
all 3450
imp 779 89
all 3452
imp 3453 89
= 803 243
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 241 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
all 3464
spec 420 449 946
spec 3465 127 3466
spec 3454 5 3467
imp 1809 3093
imp 873 3469
all 3470
all 3471
imp 3472 89
all 3473
imp 3474 89
* 641 449
s 3476
= 169 3477
imp 3478 89
all 3479
imp 3480 89
* 1 3477
+ 3482 17
= 5 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3481 3488
imp 3489 89
imp 3224 3093
imp 763 3491
all 3492
all 3493
imp 3494 89
imp 3490 3495
imp 3496 89
imp 3497 89
all 3498
= 216 449
imp 3500 89
all 3501
imp 3502 89
imp 2864 255
imp 329 3504
all 3505
* 643 251
s 3507
= 169 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 17
= 5 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
= 251 805
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 802 3526
imp 3527 89
= 112 805
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 802 3533
imp 3534 89
imp 3528 3535
imp 1061 3536
all 3537
all 3538
imp 3539 89
imp 3521 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 2864 3545
imp 3506 3546
imp 3503 3547
= 216 251
imp 3549 89
all 3550
imp 3551 89
imp 364 959
imp 329 3553
all 3554
= 5 2592
imp 3556 89
all 3557
imp 3558 89
imp 3559 89
imp 2591 3560
imp 3561 89
= 599 1802
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
imp 1800 3567
imp 3568 89
= 112 1802
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
imp 1800 3574
imp 3575 89
imp 3569 3576
imp 592 3577
all 3578
all 3579
imp 3580 89
imp 3562 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3031 3586
imp 3555 3587
imp 3552 3588
all 3589
= 770 601
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 598 3595
imp 3596 89
imp 3597 615
imp 592 3598
all 3599
all 3600
imp 3601 89
imp 588 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 364 3607
imp 581 3608
imp 574 3609
all 3610
all 3611
spec 631 5 946
spec 3612 112 3613
spec 3590 17 3614
spec 3548 1 3615
mp 444 3616 946
= 8 599
imp 3618 89
all 3619
imp 3620 89
imp 3621 255
imp 329 3622
spec 3623 1 946
mp 329 3624 946
= 128 251
imp 3626 89
all 3627
imp 3628 89
= 25 449
imp 3630 89
all 3631
imp 3632 89
imp 2860 108
imp 3633 3634
spec 125 1 946
spec 124 112 3636
spec 3635 449 3637
mp 448 3638 946
mp 3629 3639 946
mp 3031 3625 3640
intro 3641
intro 3642
gen 3643
mp 456 3617 3644
= 2883 127
imp 3646 89
all 3647
imp 3648 89
imp 2903 108
imp 1973 3650
spec 124 251 3636
spec 3651 112 3652
* 641 599
s 3654
= 7 3655
imp 3656 89
all 3657
imp 3658 89
* 1 3655
+ 3660 5
= 770 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3659 3666
imp 3667 89
= 8 770
imp 3669 89
all 3670
imp 3671 89
imp 3668 3672
= 8 803
imp 3674 89
all 3675
imp 3676 89
imp 812 3677
all 3678
= 8 1098
imp 3680 89
all 3681
imp 3682 89
imp 2580 3683
all 3684
all 3685
spec 636 251 946
spec 3686 449 3687
spec 3679 17 3688
spec 3673 1 3689
mp 1709 3690 946
mp 3621 3653 3691
mp 3649 3692 946
mp 448 3645 3693
imp 1832 3535
imp 1009 3695
all 3696
all 3697
imp 3698 89
all 3699
imp 3700 89
spec 3699 1 946
= 5 449
imp 3703 89
= 745 599
imp 3705 89
all 3706
imp 3707 89
= 251 2718
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 2717 3713
imp 3714 89
= 127 2718
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 2717 3720
imp 3721 89
imp 3715 3722
imp 3708 3723
= 449 1802
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
imp 1800 3729
imp 3730 89
imp 3569 3731
imp 1600 3732
all 3733
spec 3734 5 946
spec 3724 1 3735
mp 763 3736 946
* 383 1098
s 3738
= 7 3739
imp 3740 89
all 3741
imp 3742 89
* 1 3739
+ 3744 5
= 1364 3745
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 3743 3750
imp 3751 89
imp 3752 3715
imp 3708 3753
imp 1856 3569
imp 1600 3755
all 3756
spec 3757 5 946
spec 3754 1 3758
mp 763 3759 946
mp 1809 3760 946
mp 3224 3737 3761
intro 3762
= 25 251
imp 3764 89
all 3765
imp 3766 89
spec 1977 449 1978
spec 1984 449 1985
mp 873 3769 946
mp 3767 3768 3770
mp 3704 3771 946
mp 763 3763 3772
mp 3093 946 3773
intro 3774
* 6 770
s 3776
= 169 3777
imp 3778 89
all 3779
imp 3780 89
* 1 3777
+ 3782 17
= 127 3783
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 3781 3788
imp 3789 89
subst 2029 5 449 946 2031
* 869 803
s 3792
= 7 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 5
= 1098 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
* 1005 770
s 3807
= 7 3808
imp 3809 89
all 3810
imp 3811 89
* 1 3808
+ 3813 5
= 127 3814
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 3812 3819
imp 3820 89
= 642 3793
imp 3822 89
all 3823
imp 3824 89
+ 3798 127
= 1098 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
* 1005 1098
s 3834
= 1462 3835
imp 3836 89
all 3837
imp 3838 89
* 1 3835
+ 3840 449
= 1364 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
imp 3839 3846
imp 3847 89
= 7 3835
imp 3849 89
all 3850
imp 3851 89
+ 3840 5
= 1364 3853
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
imp 3852 3858
imp 3859 89
= 127 1
imp 3860 3861
imp 3848 3862
* 1242 1364
s 3864
= 169 3865
imp 3866 89
all 3867
imp 3868 89
* 1 3865
+ 3870 17
= 1411 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3869 3876
imp 3877 89
= 7 3865
imp 3879 89
all 3880
imp 3881 89
+ 3870 5
= 1411 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3882 3888
imp 3889 89
imp 3890 104
imp 3878 3891
all 3892
* 383 1411
s 3894
= 169 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 17
= 1887 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
= 7 3895
imp 3909 89
all 3910
imp 3911 89
+ 3900 5
= 1887 3913
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 3912 3918
imp 3919 89
imp 3920 104
imp 3908 3921
all 3922
all 3923
= 1908 543
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 541 3929
imp 3930 89
= 1908 697
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 696 3936
imp 3937 89
imp 3938 104
imp 3931 3939
all 3940
all 3941
all 3942
spec 710 803 946
spec 3943 770 3944
spec 3924 449 3945
spec 3893 112 3946
spec 3863 1 3947
mp 3833 3948 946
mp 3806 3949 946
subst 3821 112 1 3950 946
intro 3951
* 6 1098
s 3953
= 169 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 17
= 1364 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
= 1 251
refl 449
law 3969
subst 3968 449 5 3791 3970
subst 3967 5 449 3971 946
mp 3806 3952 3972
subst 3790 449 5 3791 3973
mp 3093 946 3974
intro 3975
mp 3704 3775 3976
intro 3977
dne 3978
intro 3979
intro 3980
gen 3981
gen 3982
mp 3472 3702 3983
intro 3984
intro 3985
mp 3494 946 946
intro 3987
intro 3988
mp 3496 946 3989
intro 3990
dne 3991
mp 3494 3986 3992
intro 3993
mp 3490 946 946
intro 3995
intro 3996
mp 3496 946 3997
intro 3998
dne 3999
mp 3490 3994 4000
intro 4001
mp 3497 4002 946
mp 3701 946 4003
intro 4004
gen 4005
mp 3499 3694 4006
intro 4007
dne 4008
mp 3475 946 4009
intro 4010
gen 4011
mp 3451 3468 4012
intro 4013
dne 4014
mp 3449 946 4015
intro 4016
gen 4017
mp 3350 3438 4018
intro 4019
dne 4020
intro 4021
= 25 168
imp 4023 89
all 4024
imp 4025 89
imp 186 108
imp 4026 4027
spec 124 193 3636
spec 4028 17 4029
spec 102 1 946
mp 102 4030 4031
mp 504 4032 946
mp 364 4022 4033
intro 4034
intro 4035
gen 4036
mp 3374 3437 4037
mp 3353 3361 4038
intro 4039
intro 4040
intro 4041
gen 4042
gen 4043
gen 4044
gen 4045
mp 744 3340 4046
intro 4047
+ 551 5
= 4049 449
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
imp 696 4054
imp 4055 89
+ 551 17
= 4057 449
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 541 4062
imp 4063 89
= 745 3477
imp 4065 89
all 4066
imp 4067 89
* 3477 1
+ 4069 112
= 4070 251
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4068 4075
imp 4076 89
= 7 3477
imp 4078 89
all 4079
imp 4080 89
+ 4069 5
= 4082 251
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4089 1974
imp 4077 4090
* 3508 1
+ 4092 17
= 4093 599
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 3512 4098
imp 4099 89
= 7 3508
imp 4101 89
all 4102
imp 4103 89
+ 4092 5
= 4105 599
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 104
imp 4100 4113
all 4114
= 667 770
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 666 4120
imp 4121 89
= 389 770
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 387 4127
imp 4128 89
imp 4129 104
imp 4122 4130
all 4131
all 4132
spec 686 127 946
spec 4133 236 4134
spec 4115 5 4135
spec 4091 1 4136
+ 3482 5
= 251 4138
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 4081 4143
imp 4144 89
imp 4145 4089
* 594 1
+ 4147 5
= 4148 599
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 598 4153
imp 4154 89
imp 608 4155
all 4156
= 770 243
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 241 4162
imp 4163 89
= 403 770
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 241 4169
imp 4170 89
imp 4164 4171
all 4172
all 4173
spec 691 127 946
spec 4174 112 4175
spec 4157 17 4176
spec 4146 5 4177
mp 550 4178 946
mp 4064 4137 4179
spec 4146 1 4177
mp 704 4181 946
mp 4056 4180 4182
intro 4183
intro 4184
gen 4185
gen 4186
gen 4187
gen 4188
gen 4189
mp 711 4048 4190
intro 4191
mp 241 946 946
intro 4193
intro 4194
mp 249 946 4195
intro 4196
dne 4197
mp 241 946 4198
mp 247 946 946
intro 4200
intro 4201
mp 249 946 4202
intro 4203
dne 4204
spec 4059 1 946
* 509 5
+ 4207 17
= 4208 1
= 1 449
refl 127
law 4211
subst 4210 127 243 946 4212
= 4208 42
= 551 542
spec 66 237 946
spec 4215 1 4216
refl 403
law 4218
subst 4214 402 242 4217 4219
subst 4209 243 127 4213 4220
mp 404 4206 4221
intro 4222
mp 4061 946 4223
intro 4224
gen 4225
mp 246 4205 4226
intro 4227
dne 4228
mp 407 4199 4229
intro 4230
intro 4231
gen 4232
gen 4233
gen 4234
gen 4235
mp 692 4192 4236
intro 4237
imp 653 89
all 4239
= 112 17
+ 648 17
= 649 4242
+ 1 127
= 4244 3147
= 127 112
imp 4245 4246
+ 1 449
= 4248 13
= 449 5
imp 4249 4250
all 4251
spec 46 112 946
spec 4252 17 4253
spec 4247 648 4254
* 643 17
+ 4256 127
= 4257 1
= 251 1
* 643 1
+ 4260 112
+ 4256 112
= 4261 4262
= 1 5
imp 364 1974
imp 121 4265
spec 214 5 946
spec 4266 1 4267
= 745 643
imp 4269 89
all 4270
imp 4271 89
= 642 869
imp 4273 89
all 4274
imp 4275 89
+ 1065 112
= 4277 251
+ 4260 127
= 4279 251
imp 4280 204
imp 4278 4281
imp 4276 4282
= 1462 1005
imp 4284 89
all 4285
imp 4286 89
+ 2959 127
= 4288 599
* 869 1
+ 4290 449
= 4291 599
imp 4292 204
imp 4289 4293
imp 4287 4294
all 4295
= 2418 1242
imp 4297 89
all 4298
imp 4299 89
+ 3156 449
= 4301 770
* 1005 1
+ 4303 17
= 4304 770
imp 4305 204
imp 4302 4306
imp 4300 4307
all 4308
all 4309
= 642 1320
imp 4311 89
all 4312
imp 4313 89
* 1242 5
+ 4315 112
= 4316 803
* 1242 1
+ 4318 17
= 4319 803
imp 4320 204
imp 4317 4321
imp 4314 4322
all 4323
all 4324
all 4325
= 649 1098
= 652 1098
imp 4328 204
imp 4327 4329
imp 647 4330
all 4331
all 4332
all 4333
all 4334
spec 661 449 946
spec 4335 127 4336
spec 4326 17 4337
spec 4310 112 4338
spec 4296 1 4339
spec 4283 5 4340
mp 4272 4341 946
mp 653 4342 946
mp 650 4343 946
mp 108 4268 4344
= 1462 869
imp 4346 89
all 4347
imp 4348 89
= 4257 251
= 4261 251
imp 4351 364
imp 4350 4352
imp 4349 4353
= 2418 1005
imp 4355 89
all 4356
imp 4357 89
+ 2959 449
= 4359 599
+ 4290 127
= 4361 599
imp 4362 204
imp 4360 4363
imp 4358 4364
all 4365
= 2085 1242
imp 4367 89
all 4368
imp 4369 89
+ 3156 251
= 4371 770
imp 4372 4306
imp 4370 4373
all 4374
all 4375
spec 4326 112 4337
spec 4376 17 4377
spec 4366 5 4378
spec 4354 1 4379
mp 647 4380 946
mp 650 4381 946
mp 653 4382 946
mp 204 4345 4383
subst 2029 5 1 4384 2031
refl 1
law 4386
subst 4264 1 5 4385 4387
refl 4242
law 4389
subst 4263 5 1 4388 4390
= 1 4277
refl 652
law 4393
subst 4392 652 449 946 4394
subst 4259 652 4242 4391 4395
subst 4258 449 4242 4396 946
mp 4243 4255 4397
mp 4241 946 4398
intro 4399
gen 4400
mp 4240 946 4401
intro 4402
dne 4403
mp 37 946 4404
intro 4405
gen 4406
mp 670 946 4407
intro 4408
dne 4409
intro 4410
mp 678 946 946
intro 4412
intro 4413
mp 680 946 4414
intro 4415
dne 4416
mp 678 4411 4417
intro 4418
mp 387 946 946
intro 4420
intro 4421
mp 680 946 4422
intro 4423
dne 4424
mp 387 4419 4425
intro 4426
mp 681 4427 946
intro 4428
mp 671 946 946
intro 4430
intro 4431
mp 673 946 4432
intro 4433
dne 4434
mp 671 4429 4435
intro 4436
mp 666 946 946
intro 4438
intro 4439
mp 673 946 4440
intro 4441
dne 4442
mp 666 4437 4443
intro 4444
mp 674 4445 946
intro 4446
intro 4447
gen 4448
gen 4449
gen 4450
gen 4451
mp 687 4238 4452
intro 4453
s 4257
+ 4455 1
= 4456 4257
imp 4457 89
all 4458
imp 4459 89
spec 181 649 946
+ 4277 1
= 4462 4257
imp 4463 89
all 4464
imp 4465 89
= 4456 4277
imp 4467 89
all 4468
imp 4469 89
* 869 112
+ 4471 449
s 4472
+ 4473 1
* 869 17
+ 4475 127
= 4474 4476
imp 4477 89
all 4478
imp 4479 89
+ 4476 1
= 4481 5
imp 4482 89
all 4483
imp 4484 89
= 4474 5
imp 4486 89
all 4487
imp 4488 89
imp 4485 4489
imp 4480 4490
* 1005 127
+ 4492 251
s 4493
+ 4494 1
= 4495 17
imp 4496 89
all 4497
imp 4498 89
= 4495 5
imp 4500 89
all 4501
imp 4502 89
imp 108 4503
imp 4499 4504
all 4505
s 649
spec 125 4507 946
spec 4506 652 4508
spec 4491 649 4509
+ 4256 643
+ 4511 1
= 4512 4277
imp 4513 89
all 4514
imp 4515 89
= 4456 4511
imp 4517 89
all 4518
imp 4519 89
+ 4471 869
= 4474 4521
imp 4522 89
all 4523
imp 4524 89
+ 4521 1
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 4489
imp 4525 4531
+ 648 641
spec 4506 4533 4508
spec 4532 652 4534
+ 4256 641
+ 4536 1
= 4537 4511
imp 4538 89
all 4539
imp 4540 89
= 4456 4536
imp 4542 89
all 4543
imp 4544 89
+ 4471 643
= 4474 4546
imp 4547 89
all 4548
imp 4549 89
+ 4546 1
= 4551 5
imp 4552 89
all 4553
imp 4554 89
imp 4555 4489
imp 4550 4556
+ 648 383
spec 4506 4558 4508
spec 4557 4533 4559
= 4507 4558
= 4455 1
imp 4562 4489
spec 110 4507 946
spec 4563 4558 4564
= 1 4536
addS 648 112
law 4567
refl 4558
law 4569
subst 4566 4558 4507 4568 4570
mp 4561 4565 4571
mp 4545 4560 4572
+ 4256 1
= 4574 4256
imp 4575 89
all 4576
imp 4577 89
+ 4471 1
= 4579 4471
imp 4580 89
all 4581
imp 4582 89
= 1462 5
imp 4584 89
all 4585
imp 4586 89
+ 4471 5
= 4551 4588
imp 4589 89
all 4590
imp 4591 89
imp 4587 4592
imp 4583 4593
+ 4492 1
= 4595 4492
imp 4596 89
all 4597
imp 4598 89
+ 4492 17
+ 4600 1
+ 4492 5
= 4601 4602
imp 4603 89
all 4604
imp 4605 89
imp 108 4606
imp 4599 4607
all 4608
+ 2199 1
= 4610 112
imp 4611 89
all 4612
imp 4613 89
+ 2199 17
+ 4615 1
= 4616 135
imp 4617 89
all 4618
imp 4619 89
imp 108 4620
imp 4614 4621
all 4622
all 4623
spec 144 648 946
spec 4624 648 4625
spec 4609 383 4626
spec 4594 641 4627
spec 92 648 946
mp 4578 4628 4629
mp 647 4630 946
mp 4541 4573 4631
mp 4520 4535 4632
+ 1065 1
= 4634 4277
imp 4635 89
all 4636
imp 4637 89
= 4512 1065
imp 4639 89
all 4640
imp 4641 89
= 4526 4475
imp 4643 89
all 4644
imp 4645 89
+ 4475 1
= 4647 5
imp 4648 89
all 4649
imp 4650 89
imp 4651 4530
imp 4646 4652
+ 4492 1005
+ 4654 1
= 4655 17
imp 4656 89
all 4657
imp 4658 89
= 4655 5
imp 4660 89
all 4661
imp 4662 89
imp 108 4663
imp 4659 4664
all 4665
spec 125 4533 946
spec 4666 651 4667
spec 4653 652 4668
* 643 168
+ 4670 1
= 4671 1065
imp 4672 89
all 4673
imp 4674 89
= 4512 4670
imp 4676 89
all 4677
imp 4678 89
* 869 383
= 4526 4680
imp 4681 89
all 4682
imp 4683 89
+ 4680 1
= 4685 5
imp 4686 89
all 4687
imp 4688 89
imp 4689 4530
imp 4684 4690
* 641 6
spec 4666 4692 4667
spec 4691 651 4693
= 4533 4692
= 4511 1
imp 4696 4530
spec 110 4533 946
spec 4697 4692 4698
= 1 4670
mulS 641 5
law 4701
refl 4692
law 4703
subst 4700 4692 4533 4702 4704
mp 4695 4699 4705
mp 4679 4694 4706
= 1462 643
imp 4708 89
all 4709
imp 4710 89
= 2418 869
imp 4712 89
all 4713
imp 4714 89
= 4685 2959
imp 4716 89
all 4717
imp 4718 89
imp 1665 4719
imp 4715 4720
= 2085 1005
imp 4722 89
all 4723
imp 4724 89
* 1005 17
+ 4726 1
= 4727 3156
imp 4728 89
all 4729
imp 4730 89
imp 108 4731
imp 4725 4732
all 4733
= 2098 112
imp 4735 89
all 4736
imp 4737 89
* 1242 17
+ 4739 1
= 4740 148
imp 4741 89
all 4742
imp 4743 89
imp 108 4744
imp 4738 4745
all 4746
all 4747
spec 157 641 946
spec 4748 641 4749
spec 4734 6 4750
spec 4721 1 4751
spec 92 641 946
mp 4711 4752 4753
mp 186 4754 946
mp 4675 4707 4755
mp 4642 4669 4756
= 652 652
spec 4636 17 946
mp 4758 4759 4394
intro 4760
mp 4638 4757 4761
mp 4516 4633 4762
mp 4470 4510 4763
= 652 649
= 4277 1
imp 4766 4485
spec 110 652 946
spec 4767 649 4768
= 1 4257
refl 649
law 4771
subst 4770 649 449 946 4772
subst 4766 449 649 4773 946
mp 4765 4769 4774
mp 4466 4764 4775
mp 4460 4461 4776
intro 4777
imp 204 89
spec 639 1 946
spec 638 5 4780
mp 4779 4781 946
mp 186 4778 4782
intro 4783
dne 4784
intro 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
gen 4791
gen 4792
gen 4793
mp 662 4454 4794
intro 4795
imp 4264 89
spec 210 1 946
spec 209 5 4798
imp 372 364
spec 206 5 946
spec 4800 1 4801
mp 200 4802 946
mp 204 4799 4803
imp 1974 121
spec 110 5 946
spec 4805 1 4806
subst 4264 1 5 946 4387
mp 104 4807 4808
mp 108 946 4809
intro 4810
mp 4797 4804 4811
intro 4812
gen 4813
gen 4814
mp 640 4796 4815
intro 4816
+ 5 242
= 4818 127
spec 3631 242 946
* 5 509
+ 17 4821
= 4822 1
= 25 42
spec 15 5 946
spec 4824 242 4825
subst 4823 243 127 4213 4826
mp 4819 4820 4827
intro 4828
mp 3633 946 4829
intro 4830
gen 4831
mp 246 4205 4832
intro 4833
dne 4834
intro 4835
gen 4836
gen 4837
gen 4838
gen 4839
mp 637 4817 4840
intro 4841
= 7 127
imp 4843 89
all 4844
imp 4845 89
* 6 449
s 4847
* 4848 1
* 3477 17
s 4850
= 4849 4851
imp 4852 89
all 4853
imp 4854 89
imp 4846 4855
all 4856
imp 4857 89
all 4858
imp 204 453
imp 329 4860
all 4861
* 6 251
s 4863
* 4864 1
* 1696 17
s 4866
= 4865 4867
imp 4868 89
all 4869
imp 4870 89
imp 504 4871
all 4872
imp 4873 89
all 4874
imp 4875 89
imp 4862 4876
imp 444 4877
spec 523 17 946
spec 4878 5 4879
mp 574 4880 946
mp 581 4881 946
+ 3482 112
= 5 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4068 4888
imp 4889 89
imp 779 3093
imp 763 4891
all 4892
all 4893
imp 4894 89
imp 4890 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
s 4207
* 508 449
+ 4902 17
* 4901 4903
+ 449 4904
= 4905 543
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 541 4910
imp 4911 89
* 3508 112
s 4913
* 3507 599
+ 4915 127
* 4914 4916
+ 599 4917
= 4918 601
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 598 4923
imp 4924 89
imp 608 4925
imp 592 4926
all 4927
all 4928
imp 4929 89
imp 4912 4930
imp 4931 89
s 402
* 236 127
+ 4934 5
* 4933 4935
+ 127 4936
spec 4898 4937 946
= 25 508
imp 4939 89
all 4940
imp 4941 89
imp 121 1983
spec 175 5 946
spec 4943 236 4944
= 128 508
imp 4946 89
all 4947
imp 4948 89
= 25 127
imp 4950 89
all 4951
imp 4952 89
= 113 449
imp 4954 89
all 4955
imp 4956 89
imp 2860 121
imp 4957 4958
= 128 17
imp 4960 89
all 4961
imp 4962 89
imp 108 715
imp 4963 4964
all 4965
spec 125 5 946
spec 4966 112 4967
spec 4959 236 4968
mp 4953 4969 946
+ 1557 1
= 4971 508
imp 4972 89
all 4973
imp 4974 89
= 128 1557
imp 4976 89
all 4977
imp 4978 89
* 51 449
= 2856 4980
imp 4981 89
all 4982
imp 4983 89
+ 4980 1
= 4985 5
imp 4986 89
all 4987
imp 4988 89
imp 4989 2860
imp 4984 4990
= 2868 17
imp 4992 89
all 4993
imp 4994 89
imp 108 2872
imp 4995 4996
all 4997
spec 125 112 946
spec 4998 1534 4999
spec 4991 236 5000
= 112 1534
imp 3861 2860
spec 110 112 946
spec 5003 1534 5004
= 1 1557
spec 56 112 946
refl 1534
law 5008
subst 5006 1534 112 5007 5009
mp 5002 5005 5010
mp 4979 5001 5011
= 128 127
imp 5013 89
all 5014
imp 5015 89
= 216 383
imp 5017 89
all 5018
imp 5019 89
= 216 641
imp 5021 89
all 5022
imp 5023 89
= 4985 648
imp 5025 89
all 5026
imp 5027 89
imp 2860 5028
imp 5024 5029
= 216 643
imp 5031 89
all 5032
imp 5033 89
+ 1572 1
= 5035 1065
imp 5036 89
all 5037
imp 5038 89
imp 108 5039
imp 5034 5040
all 5041
= 5035 148
imp 5043 89
all 5044
imp 5045 89
imp 108 5046
imp 574 5047
all 5048
all 5049
spec 157 51 946
spec 5050 168 5051
spec 5042 112 5052
spec 5030 112 5053
spec 320 17 946
mp 5020 5054 5055
spec 92 112 946
mp 5016 5056 5057
mp 4975 5012 5058
mp 4949 4970 5059
mp 4942 4945 5060
mp 541 946 5061
* 1 4935
+ 5063 127
* 5064 237
+ 5065 5
= 4937 5066
spec 4907 5064 946
s 551
* 5069 4903
+ 449 5070
* 1 4903
+ 5072 449
* 5073 509
+ 5074 17
= 5071 5075
s 4069
* 3476 251
+ 5078 5
* 5077 5079
+ 251 5080
* 1 5079
+ 5082 251
* 5083 3477
+ 5084 5
= 5081 5085
all 5086
s 4092
* 3507 17
+ 5089 5
* 5088 5090
+ 17 5091
* 1 5090
+ 5093 17
* 5094 3508
+ 5095 5
= 5092 5096
all 5097
all 5098
spec 536 236 946
spec 5099 127 5100
spec 5087 5 5101
spec 5076 1 5102
mp 5067 5068 5103
intro 5104
mp 4909 5062 5105
intro 5106
mp 4912 946 5107
= 4147 4917
imp 5109 89
all 5110
imp 5111 89
* 2555 1
= 5113 5
imp 5114 89
all 5115
imp 5116 89
+ 770 5
= 5118 2592
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 2591 5123
imp 5124 89
imp 5117 5125
imp 2599 5126
+ 5078 112
* 4851 5128
= 169 2601
imp 5130 89
all 5131
imp 5132 89
+ 2606 17
= 803 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
* 2601 1
= 5142 5
imp 5143 89
all 5144
imp 5145 89
+ 803 5
= 5147 5134
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5133 5152
imp 5153 89
imp 5146 5154
imp 5141 5155
all 5156
= 169 3232
imp 5158 89
all 5159
imp 5160 89
+ 3237 17
= 1098 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5161 5167
imp 5168 89
* 3232 1
= 5170 5
imp 5171 89
all 5172
imp 5173 89
+ 1098 5
= 5175 5162
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
imp 5161 5180
imp 5181 89
imp 5174 5182
imp 5169 5183
all 5184
all 5185
= 1364 543
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 541 5191
imp 5192 89
+ 1364 5
= 5194 543
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 541 5199
imp 5200 89
imp 555 5201
imp 5193 5202
all 5203
all 5204
all 5205
spec 569 251 946
spec 5206 449 5207
spec 5186 5 5208
spec 5157 1 5209
spec 5127 5129 5210
mp 608 5211 946
= 4147 4914
imp 5213 89
all 5214
imp 5215 89
* 869 599
s 5217
* 5218 127
s 5219
= 5113 5220
imp 5221 89
all 5222
imp 5223 89
* 5220 5
= 5113 5225
imp 5226 89
all 5227
imp 5228 89
imp 5224 5229
= 5142 17
imp 5231 89
all 5232
imp 5233 89
= 5142 69
imp 5235 89
all 5236
imp 5237 89
imp 5234 5238
all 5239
spec 349 4848 946
spec 5240 4851 5241
spec 5230 5128 5242
= 7 251
imp 5244 89
all 5245
imp 5246 89
* 6 599
s 5248
* 5249 1
= 5250 5220
imp 5251 89
all 5252
imp 5253 89
imp 5247 5254
spec 5255 5 946
mp 592 5256 946
mp 5216 5243 5257
mp 5112 5212 5258
intro 5259
intro 5260
gen 5261
gen 5262
mp 4929 5108 5263
intro 5264
mp 4932 4938 5265
intro 5266
mp 4900 946 5267
intro 5268
gen 5269
mp 4859 4882 5270
intro 5271
dne 5272
intro 5273
intro 5274
intro 5275
gen 5276
gen 5277
gen 5278
gen 5279
mp 632 4842 5280
intro 5281
mp 541 946 946
intro 5283
intro 5284
mp 549 946 5285
intro 5286
dne 5287
mp 541 946 5288
mp 547 946 946
intro 5290
intro 5291
mp 549 946 5292
intro 5293
dne 5294
+ 251 17
= 5296 4883
imp 5297 89
all 5298
imp 5299 89
= 4069 17
imp 5301 89
all 5302
+ 599 112
+ 3513 127
= 5304 5305
imp 5306 89
all 5307
imp 5308 89
* 8 3477
+ 5310 112
= 5296 5311
spec 5307 8 946
* 18 3508
+ 5314 127
= 3147 5315
* 5 3477
+ 5317 112
= 1 599
refl 251
law 5320
subst 5319 251 5318 946 5321
* 17 3508
+ 5323 127
+ 5324 1
= 5325 5315
= 1 112
* 3508 5
= 1 5328
refl 4069
law 5330
subst 5329 4069 17 946 5331
refl 17
law 5333
subst 5327 17 4069 5332 5334
+ 5324 5328
= 5336 1
* 127 449
* 1 5338
* 1 449
* 5 5338
* 5 449
+ 5342 112
+ 5341 5343
+ 5 5344
+ 5340 5345
+ 5339 5346
+ 1 5347
= 1 5315
= 5315 1
+ 5341 5342
+ 5 5351
+ 5340 5352
+ 5339 5353
+ 1 5354
+ 5355 112
* 449 251
* 5 5357
* 5 251
* 17 5357
* 17 251
+ 5360 5361
+ 17 5362
+ 5359 5363
+ 5358 5364
+ 5 5365
+ 5366 127
= 5367 1
+ 5354 112
+ 1 5369
+ 5365 127
+ 5 5371
= 5372 8
= 5371 1
+ 5353 112
+ 5339 5375
+ 5364 127
+ 5358 5377
+ 5358 1
= 5378 5379
= 5377 1
+ 5352 112
+ 5340 5382
+ 5363 127
+ 5359 5384
+ 5359 1
= 5385 5386
= 5384 1
+ 5351 112
+ 5 5389
+ 5362 127
+ 17 5391
= 5392 25
+ 5362 1
+ 5361 1
+ 5360 5395
= 5394 5396
* 251 599
* 112 5398
+ 5399 5
+ 5400 1
+ 5399 8
= 5401 5402
all 5403
spec 23 5341 946
spec 5404 5342 5405
spec 5397 112 5406
refl 5390
law 5408
subst 5393 5389 5344 5407 5409
+ 5363 1
+ 17 5394
= 5411 5412
+ 112 8
= 159 5414
all 5415
spec 23 5 946
spec 5416 5351 5417
spec 5413 112 5418
subst 5388 5390 5345 5410 5419
refl 5383
law 5421
subst 5387 5382 5345 5420 5422
+ 5364 1
+ 5359 5411
= 5424 5425
* 17 599
+ 5427 5
+ 5428 1
+ 5427 8
= 5429 5430
all 5431
spec 23 5340 946
spec 5432 5352 5433
spec 5426 112 5434
subst 5381 5383 5346 5423 5435
refl 5376
law 5437
subst 5380 5375 5346 5436 5438
+ 5365 1
+ 5358 5424
= 5440 5441
* 17 5398
+ 5443 5
+ 5444 1
+ 5443 8
= 5445 5446
all 5447
spec 23 5339 946
spec 5448 5353 5449
spec 5442 112 5450
subst 5374 5376 5347 5439 5451
refl 5370
law 5453
subst 5373 5369 5347 5452 5454
+ 5366 1
+ 5 5440
= 5456 5457
spec 23 1 946
spec 22 5354 5459
spec 5458 112 5460
subst 5368 5370 5348 5455 5461
= 5315 4244
= 5314 1
+ 5338 449
+ 51 5465
* 13 5466
+ 5 17
+ 5357 251
+ 51 5469
* 5468 5470
= 5471 1
+ 5339 5340
+ 1 5473
+ 5474 5352
+ 5358 5359
+ 5 5476
+ 5477 5363
= 5478 1
+ 5473 5352
+ 1 5480
+ 5476 5363
+ 5 5482
= 5483 8
+ 5476 1
+ 5358 5386
= 5485 5486
spec 5448 5340 5449
spec 5487 5352 5488
refl 5481
law 5490
subst 5484 5480 5354 5489 5491
+ 5477 1
+ 5 5485
= 5493 5494
spec 22 5473 5459
spec 5495 5352 5496
subst 5479 5481 5355 5492 5497
* 1 5466
* 5 5466
+ 5499 5500
* 5 5470
* 17 5470
+ 5502 5503
= 5504 1
+ 5474 5500
+ 5477 5503
= 5507 5493
= 5503 1
* 5 51
* 5 5465
+ 5510 5511
* 17 51
* 17 5469
+ 5513 5514
= 5515 1
+ 5 5511
+ 17 5514
= 5518 25
+ 5357 1
* 17 5520
+ 5360 70
= 5521 5522
* 112 8
+ 148 338
= 5524 5525
all 5526
spec 74 5 946
spec 5527 5338 5528
spec 5523 449 5529
refl 5517
law 5531
subst 5519 5511 5351 5530 5532
+ 1 5514
= 5515 5534
spec 53 5 946
refl 5512
law 5537
subst 5535 5510 5 5536 5538
subst 5516 5517 5352 5533 5539
* 17 216
+ 5513 70
= 5541 5542
spec 5527 51 5528
spec 5543 5465 5544
subst 5509 5512 5352 5540 5545
refl 5506
law 5547
subst 5508 5500 5352 5546 5548
+ 1 5503
= 5504 5550
= 5502 1
* 1 5465
+ 52 5553
* 5 5469
+ 5510 5555
= 5556 1
+ 1 5553
+ 5 5555
= 5559 8
* 5 5520
+ 5358 59
= 5561 5562
spec 74 1 946
spec 73 5338 5564
spec 5563 449 5565
refl 5558
law 5567
subst 5560 5553 5473 5566 5568
+ 1 5555
= 5556 5570
spec 53 1 946
refl 5554
law 5573
subst 5571 52 1 5572 5574
subst 5557 5558 5474 5569 5575
* 5 216
+ 5510 59
= 5577 5578
spec 73 51 5564
spec 5579 5465 5580
subst 5552 5554 5474 5576 5581
refl 5501
law 5583
subst 5551 5499 5474 5582 5584
subst 5505 5506 5475 5549 5585
* 5468 1
+ 59 70
= 5587 5588
spec 80 1 946
spec 79 5 5590
spec 5589 5466 5591
subst 5472 5501 5475 5586 5592
subst 5472 5475 5355 5498 5593
* 13 3477
* 5468 3508
= 5596 5587
= 3508 1
+ 5465 51
+ 5469 51
= 5600 1
+ 51 449
+ 5338 5602
+ 5357 216
+ 51 5520
= 5604 5605
+ 5398 8
+ 5398 1
+ 5 5608
= 5607 5609
all 5610
spec 34 5338 946
spec 5611 51 5612
spec 5606 449 5613
+ 449 51
+ 5338 5615
+ 251 51
+ 5357 5617
= 5618 5520
+ 1 251
= 2868 5620
spec 15 449 946
spec 5621 51 5622
refl 5616
law 5624
subst 5619 5615 5602 5623 5625
+ 5469 1
+ 5357 2868
= 5627 5628
+ 5398 5
+ 5630 1
= 5631 5607
all 5632
spec 23 5338 946
spec 5633 449 5634
spec 5629 51 5635
subst 5601 5616 5603 5626 5636
subst 5601 5603 5466 5614 5637
s 5465
= 1 5600
+ 5465 0
s 5641
+ 5469 0
s 5643
= 5644 193
add0 5465
law 5646
refl 5642
law 5648
subst 5645 5641 5465 5647 5649
addS 5465 0
law 5651
subst 5601 5642 5639 5650 5652
refl 5599
law 5654
subst 5640 5599 5639 5653 5655
= 3508 193
= 3507 1
+ 51 127
* 5659 449
* 5602 251
= 5661 1
+ 449 5338
spec 5621 5338 5622
+ 4980 5338
* 51 251
+ 5666 5357
+ 1 5357
= 5667 5668
spec 56 449 946
refl 5665
law 5671
subst 5669 4980 449 5670 5672
* 5602 1
* 449 1
+ 55 5675
= 5674 5676
+ 51 5
* 5678 1
+ 55 59
= 5679 5680
all 5681
spec 80 51 946
spec 5682 127 5683
spec 5677 449 5684
subst 5662 5665 5663 5673 5685
subst 5662 5663 5465 5664 5686
* 1 251
= 3507 5688
= 643 1
+ 127 51
= 2856 4248
spec 15 127 946
spec 5692 51 5693
= 1 5615
= 5615 1
+ 127 0
s 5697
+ 449 0
s 5699
= 5700 193
add0 127
law 5702
refl 5698
law 5704
subst 5701 5697 127 5703 5705
addS 127 0
law 5707
subst 5696 5698 641 5706 5708
refl 5691
law 5710
subst 5695 5691 641 5709 5711
subst 5690 5691 5659 5694 5712
refl 3476
law 5714
subst 5689 641 5659 5713 5715
subst 5658 5660 5465 5687 5716
refl 3477
law 5718
subst 5657 3476 5465 5717 5719
subst 5598 5639 5599 5656 5720
subst 5598 5599 5466 5638 5721
refl 5595
law 5723
subst 5597 3477 5466 5722 5724
= 5314 3513
spec 4824 1 4825
refl 5310
law 5728
subst 5726 8 13 5727 5729
subst 5464 5595 5467 5725 5730
subst 5464 5467 5355 5594 5731
refl 5311
law 5733
subst 5463 5310 5355 5732 5734
subst 5350 5356 5348 5462 5735
subst 5349 5311 5348 5736 5734
+ 5345 5474
+ 5361 127
+ 5360 5739
+ 17 5740
+ 5741 5477
= 5742 1
+ 5340 5344
+ 5339 5744
+ 1 5745
+ 5 5746
+ 5359 5740
+ 5358 5748
+ 5 5749
+ 17 5750
= 5751 1
+ 5 5745
+ 1 5753
+ 17 5749
+ 5 5755
= 5756 8
= 5755 1
+ 5 5744
+ 5339 5759
+ 17 5748
+ 5358 5761
= 5762 5379
+ 17 5386
+ 5359 25
= 5764 5765
+ 5 113
= 5414 5767
all 5768
spec 34 5 946
spec 5769 5340 5770
spec 5766 5344 5771
refl 5760
law 5773
subst 5763 5759 5346 5772 5774
+ 17 5379
+ 5358 25
= 5776 5777
spec 5769 5339 5770
spec 5778 5744 5779
subst 5758 5760 5347 5775 5780
refl 5754
law 5782
subst 5757 5753 5347 5781 5783
spec 5769 1 5770
spec 32 5745 5785
subst 5752 5754 5348 5784 5786
+ 5344 5474
+ 5 5788
+ 5740 5477
+ 17 5790
= 5791 25
= 5790 1
+ 5340 5343
+ 5339 5794
+ 1 5795
+ 5341 5796
+ 5359 5739
+ 5358 5798
+ 5 5799
+ 5360 5800
= 5801 1
+ 5341 5795
+ 1 5803
+ 5360 5799
+ 5 5805
= 5806 8
= 5805 1
+ 5341 5794
+ 5339 5809
+ 5360 5798
+ 5358 5811
= 5812 5379
+ 5360 5386
+ 5360 1
+ 5359 5815
= 5814 5816
+ 5399 1
+ 5 5818
= 5402 5819
all 5820
spec 34 5341 946
spec 5821 5340 5822
spec 5817 5343 5823
refl 5810
law 5825
subst 5813 5809 5744 5824 5826
+ 5360 5379
+ 5358 5815
= 5828 5829
spec 5821 5339 5822
spec 5830 5794 5831
subst 5808 5810 5745 5827 5832
refl 5804
law 5834
subst 5807 5803 5745 5833 5835
+ 5360 8
+ 5 5815
= 5837 5838
spec 5821 1 5822
spec 5839 5795 5840
subst 5802 5804 5746 5836 5841
+ 5343 5474
+ 5341 5843
+ 5739 5477
+ 5360 5845
= 5846 5815
= 5845 1
+ 5340 112
+ 5339 5849
+ 1 5850
+ 5342 5851
+ 5359 127
+ 5358 5853
+ 5 5854
+ 5361 5855
= 5856 1
+ 5342 5850
+ 1 5858
+ 5361 5854
+ 5 5860
= 5861 8
= 5860 1
+ 5342 5849
+ 5339 5864
+ 5361 5853
+ 5358 5866
= 5867 5379
+ 5361 5386
+ 5359 5395
= 5869 5870
* 112 599
+ 5872 8
+ 5872 1
+ 5 5874
= 5873 5875
all 5876
spec 34 5342 946
spec 5877 5340 5878
spec 5871 112 5879
refl 5865
law 5881
subst 5868 5864 5794 5880 5882
+ 5361 5379
+ 5358 5395
= 5884 5885
spec 5877 5339 5878
spec 5886 5849 5887
subst 5863 5865 5795 5883 5888
refl 5859
law 5890
subst 5862 5858 5795 5889 5891
+ 5361 8
+ 5 5395
= 5893 5894
spec 5877 1 5878
spec 5895 5850 5896
subst 5857 5859 5796 5892 5897
+ 112 5474
+ 5342 5899
+ 127 5477
+ 5361 5901
= 5902 5395
= 5901 1
+ 112 5473
+ 1 5905
+ 127 5476
+ 5 5907
= 5908 8
= 5907 1
+ 112 5340
+ 5339 5911
+ 127 5359
+ 5358 5913
= 5914 5379
= 128 4244
spec 15 112 946
spec 5916 5340 5917
refl 5912
law 5919
subst 5915 5911 5849 5918 5920
+ 127 5379
+ 5358 128
= 5922 5923
+ 449 8
+ 5 2856
= 5925 5926
all 5927
spec 34 112 946
spec 5928 5339 5929
spec 5924 5340 5930
subst 5910 5912 5850 5921 5931
refl 5906
law 5933
subst 5909 5905 5850 5932 5934
+ 127 8
+ 5 128
= 5936 5937
spec 5928 1 5929
spec 5938 5473 5939
subst 5904 5906 5851 5935 5940
refl 5900
law 5942
subst 5903 5899 5851 5941 5943
+ 5739 1
+ 5361 128
= 5945 5946
+ 5872 5
+ 5948 1
= 5949 5873
all 5950
spec 23 5342 946
spec 5951 112 5952
spec 5947 5474 5953
subst 5848 5900 5852 5944 5954
subst 5848 5852 5796 5898 5955
refl 5844
law 5957
subst 5847 5843 5796 5956 5958
+ 5740 1
+ 5360 5945
= 5960 5961
spec 5404 5343 5405
spec 5962 5474 5963
subst 5793 5844 5797 5959 5964
subst 5793 5797 5746 5842 5965
refl 5789
law 5967
subst 5792 5788 5746 5966 5968
+ 5741 1
+ 17 5960
= 5970 5971
spec 5416 5344 5417
spec 5972 5474 5973
subst 5743 5789 5747 5969 5974
subst 5743 5747 5348 5787 5975
+ 5345 4069
+ 5741 5328
= 5978 5970
= 5328 1
* 5466 1
* 5470 5
= 5982 1
* 5465 1
+ 55 5984
* 5469 5
+ 217 5986
= 5987 1
+ 1 5984
+ 5 5986
= 5990 8
= 5986 1
* 5338 1
+ 5993 5675
* 5357 5
* 251 5
+ 5995 5996
= 5997 1
+ 5339 5675
+ 5358 5996
= 6000 5379
* 251 1
= 6002 5688
spec 66 449 946
spec 6003 1 6004
refl 5999
law 6006
subst 6001 5675 5340 6005 6007
+ 1 5996
= 5997 6009
= 5995 1
* 127 5340
* 449 5359
= 6013 1
* 1 127
* 6015 449
* 5342 1
* 5 5675
= 6017 6018
spec 86 1 946
spec 85 127 6020
spec 6019 449 6021
* 127 1
* 6023 449
* 449 5
* 6025 251
= 6026 5688
= 5675 5340
spec 66 127 946
spec 6028 1 6029
refl 6024
law 6031
subst 6027 6023 6015 6030 6032
= 1 6026
* 6025 1
* 449 59
= 6035 6036
* 5996 1
* 251 59
= 6038 6039
all 6040
spec 86 127 946
spec 6041 1 6042
spec 6037 449 6043
subst 6034 6024 6012 6044 6032
subst 6014 6024 6016 6033 6045
subst 6014 6016 5339 6022 6046
* 127 5675
* 449 5996
= 6049 5675
refl 6048
law 6051
subst 6050 5675 5340 6005 6052
* 5357 1
* 449 6002
= 6054 6055
spec 6041 449 6042
spec 6056 1 6057
subst 6011 6048 6012 6053 6058
subst 6011 6012 5339 6047 6059
refl 5994
law 6061
subst 6010 5993 5339 6060 6062
subst 5998 5999 5473 6008 6063
* 5469 1
+ 6054 6002
= 6065 6066
* 5630 1
* 5398 1
+ 6069 59
= 6068 6070
all 6071
spec 80 5338 946
spec 6072 449 6073
spec 6067 1 6074
subst 5992 5994 5473 6064 6075
refl 5989
law 6077
subst 5991 5984 5473 6076 6078
+ 1 5986
= 5987 6080
spec 56 1 946
refl 5985
law 6083
subst 6081 55 1 6082 6084
subst 5988 5989 5474 6079 6085
* 5470 1
+ 55 6065
= 6087 6088
spec 5682 5465 5683
spec 6089 1 6090
subst 5983 5985 5474 6086 6091
= 5328 64
subst 6093 3477 5466 5722 5331
subst 5980 5981 5474 6092 6094
refl 5977
law 6096
subst 5979 4069 5474 6095 6097
+ 1 5328
= 5336 6099
= 5324 1
= 5324 4244
= 5323 1
= 5323 70
refl 5317
law 6105
subst 6104 3477 5466 5722 6106
subst 6103 5500 5352 5546 6107
refl 5318
law 6109
subst 6102 5317 5352 6108 6110
subst 6101 5382 5345 5420 6111
+ 5318 4069
refl 6113
law 6114
subst 6100 5318 5345 6112 6115
subst 5337 5977 5738 6098 6116
subst 5337 5738 5348 5976 6117
subst 5337 5348 5311 5737 6118
subst 5326 4069 17 5335 6119
subst 5316 5318 251 5322 6120
mp 5312 5313 6121
intro 6122
mp 5309 946 6123
intro 6124
gen 6125
mp 5303 946 6126
intro 6127
dne 6128
mp 5300 946 6129
intro 6130
gen 6131
mp 546 5295 6132
intro 6133
dne 6134
mp 560 5289 6135
intro 6136
intro 6137
intro 6138
gen 6139
gen 6140
gen 6141
gen 6142
gen 6143
mp 570 5282 6144
intro 6145
* 127 112
+ 6147 17
* 746 6148
+ 112 6149
= 6150 1
* 5 112
* 1 6152
* 17 112
* 1 6154
* 112 112
* 17 6156
* 1 6157
+ 17 6154
+ 5 6159
+ 6158 6160
+ 6155 6161
+ 6153 6162
+ 64 6163
* 5 6148
+ 6165 112
* 6166 641
+ 6167 17
= 1 6168
= 6168 1
+ 6158 6159
+ 6155 6171
+ 6153 6172
+ 64 6173
+ 6174 5
* 5 17
* 17 127
* 5 6177
* 112 127
* 5 6179
* 127 127
* 112 6181
* 5 6182
+ 112 6179
+ 6183 6184
+ 6180 6185
+ 6178 6186
+ 6176 6187
+ 6188 17
= 6189 1
+ 6173 5
+ 64 6191
+ 6187 17
+ 6176 6193
+ 6176 1
= 6194 6195
= 6193 1
+ 6172 5
+ 6153 6198
+ 6186 17
+ 6178 6200
+ 6178 1
= 6201 6202
= 6200 1
+ 6171 5
+ 6155 6205
+ 6185 17
+ 6180 6207
+ 6180 1
= 6208 6209
= 6207 1
+ 6159 5
+ 6158 6212
+ 6184 17
+ 6183 6214
+ 6183 1
= 6215 6216
= 6214 1
+ 5 6154
+ 17 6219
+ 112 25
+ 17 113
= 6221 6222
all 5938
spec 34 17 946
spec 6224 5 6225
spec 6223 6154 6226
+ 6154 5
+ 17 6228
+ 6179 17
+ 112 6230
= 6231 113
+ 6179 1
+ 1 6179
= 6233 6234
spec 15 6154 946
spec 6235 5 6236
refl 6229
law 6238
subst 6232 6228 6219 6237 6239
+ 6184 1
+ 112 6233
= 6241 6242
+ 2946 1
= 6244 5936
all 6245
spec 23 17 946
spec 6246 6154 6247
spec 6243 5 6248
subst 6218 6229 6220 6240 6249
subst 6218 6220 6160 6227 6250
refl 6213
law 6252
subst 6217 6212 6160 6251 6253
+ 6185 1
+ 6183 6241
= 6255 6256
* 449 449
* 127 6258
* 17 6259
+ 6260 5
+ 6261 1
+ 6260 8
= 6262 6263
all 6264
spec 23 6158 946
spec 6265 6159 6266
spec 6257 5 6267
subst 6211 6213 6161 6254 6268
refl 6206
law 6270
subst 6210 6205 6161 6269 6271
+ 6186 1
+ 6180 6255
= 6273 6274
* 17 5338
+ 6276 5
+ 6277 1
+ 6276 8
= 6278 6279
all 6280
spec 23 6155 946
spec 6281 6171 6282
spec 6275 5 6283
subst 6204 6206 6162 6272 6284
refl 6199
law 6286
subst 6203 6198 6162 6285 6287
+ 6187 1
+ 6178 6273
= 6289 6290
* 112 449
* 17 6292
+ 6293 5
+ 6294 1
+ 6293 8
= 6295 6296
all 6297
spec 23 6153 946
spec 6298 6172 6299
spec 6291 5 6300
subst 6197 6199 6163 6288 6301
refl 6192
law 6303
subst 6196 6191 6163 6302 6304
+ 6188 1
+ 6176 6289
= 6306 6307
+ 6228 1
+ 6154 8
= 6309 6310
all 6311
spec 23 64 946
spec 6312 6173 6313
spec 6308 5 6314
subst 6190 6192 6164 6305 6315
= 6168 42
= 6167 1
+ 6155 17
+ 64 6319
+ 51 112
* 6320 6321
+ 6180 112
+ 6176 6323
* 6324 5659
= 6325 1
+ 64 6153
+ 6327 6172
+ 6176 6178
+ 6329 1
+ 6176 6202
= 6330 6331
spec 6312 6153 6313
spec 6332 6172 6333
* 64 6321
* 6319 6321
+ 6335 6336
* 6176 5659
* 6323 5659
+ 6338 6339
= 6340 1
+ 6327 6336
+ 6329 6339
= 6343 6330
= 6339 1
+ 6155 6158
+ 6346 6159
+ 6180 6183
+ 6348 1
+ 6180 6216
= 6349 6350
spec 6281 6158 6282
spec 6351 6159 6352
* 6155 6321
* 17 6321
+ 6354 6355
* 6180 5659
* 112 5659
+ 6357 6358
= 6359 1
+ 6346 6355
+ 6348 6358
= 6362 6349
= 6358 1
+ 5513 6154
* 112 51
+ 6366 6179
= 6367 6234
spec 53 17 946
refl 6365
law 6370
subst 6368 5513 17 6369 6371
* 112 216
+ 6366 338
= 6373 6374
* 127 8
* 127 5
+ 6377 6023
= 6376 6378
all 6379
spec 74 17 946
spec 6380 51 6381
spec 6375 112 6382
subst 6364 6365 6159 6372 6383
refl 6361
law 6385
subst 6363 6355 6159 6384 6386
+ 1 6358
= 6359 6388
= 6357 1
* 6155 51
* 6155 112
+ 6391 6392
* 6180 51
* 6180 127
+ 6394 6395
= 6396 1
+ 6155 6392
+ 6180 6395
= 6399 6209
= 6395 1
* 6154 112
* 1 6402
* 6179 127
* 5 6404
= 6405 59
* 6179 1
* 112 6023
= 6407 6408
* 6377 1
* 127 59
= 6410 6411
all 6412
spec 86 17 946
spec 6413 112 6414
spec 6409 112 6415
refl 6403
law 6417
subst 6406 6402 6157 6416 6418
* 6180 1
* 5 6407
= 6420 6421
spec 85 6154 6020
spec 6422 112 6423
subst 6401 6403 6158 6419 6424
refl 6398
law 6426
subst 6400 6392 6158 6425 6427
+ 1 6395
= 6396 6429
spec 53 6155 946
refl 6393
law 6432
subst 6430 6391 6155 6431 6433
subst 6397 6398 6346 6428 6434
* 6180 216
+ 6394 6420
= 6436 6437
* 6276 8
* 6276 5
* 6276 1
+ 6440 6441
= 6439 6442
all 6443
spec 74 6155 946
spec 6444 51 6445
spec 6438 112 6446
subst 6390 6393 6346 6435 6447
refl 6356
law 6449
subst 6389 6354 6346 6448 6450
subst 6360 6361 6347 6387 6451
* 6323 1
+ 6420 338
= 6453 6454
* 6277 1
+ 6441 59
= 6456 6457
all 6458
spec 80 6155 946
spec 6459 17 6460
spec 6455 6321 6461
subst 6345 6356 6347 6452 6462
subst 6345 6347 6172 6353 6463
refl 6342
law 6465
subst 6344 6336 6172 6464 6466
+ 1 6339
= 6340 6468
= 6338 1
* 64 51
* 64 112
+ 6471 6472
* 6176 51
* 6176 127
+ 6474 6475
= 6476 1
+ 64 6472
+ 6176 6475
= 6479 6195
* 6176 1
* 5 70
= 6481 6482
spec 85 5 6020
spec 6483 112 6484
refl 6478
law 6486
subst 6480 6472 6153 6485 6487
+ 1 6475
= 6476 6489
spec 53 64 946
refl 6473
law 6492
subst 6490 6471 64 6491 6493
subst 6477 6478 6327 6488 6494
* 6176 216
+ 6474 6481
= 6496 6497
* 6154 8
* 6154 5
* 6154 1
+ 6500 6501
= 6499 6502
all 6503
spec 74 64 946
spec 6504 51 6505
spec 6498 112 6506
subst 6470 6473 6327 6495 6507
refl 6337
law 6509
subst 6469 6335 6327 6508 6510
subst 6341 6342 6328 6467 6511
* 6324 1
+ 6481 6453
= 6513 6514
* 6228 1
+ 6501 59
= 6516 6517
all 6518
spec 80 64 946
spec 6519 6319 6520
spec 6515 6321 6521
subst 6326 6337 6328 6512 6522
subst 6326 6328 6174 6334 6523
* 6320 383
* 6324 641
= 6526 6513
= 641 1
+ 112 51
spec 5916 51 5917
= 1 5691
= 5691 1
+ 112 0
s 6533
= 5698 193
add0 112
law 6536
refl 6534
law 6538
subst 6535 6533 112 6537 6539
addS 112 0
law 6541
subst 6532 6534 383 6540 6542
refl 6529
law 6544
subst 6531 6529 383 6543 6545
subst 6528 6529 6321 6530 6546
refl 6525
law 6548
subst 6527 383 6321 6547 6549
* 1 641
= 6167 6551
= 6166 1
+ 64 6155
+ 6554 17
+ 6176 6180
+ 6556 1
+ 6176 6209
= 6557 6558
spec 6312 6155 6313
spec 6559 17 6560
= 6166 3147
= 6165 1
* 1 6219
* 5 25
+ 6176 59
= 6565 6566
spec 73 5 5564
spec 6567 6154 6568
= 6165 59
= 6148 1
= 6148 42
= 6023 6015
spec 66 112 946
spec 6573 17 6574
refl 526
law 6576
subst 6572 433 6154 6575 6577
subst 6571 6228 6219 6237 6578
refl 529
law 6580
subst 6570 526 6219 6579 6581
subst 6563 6564 6554 6569 6582
refl 530
law 6584
subst 6562 529 6554 6583 6585
subst 6553 6555 6320 6561 6586
refl 531
law 6588
subst 6552 530 6320 6587 6589
subst 6318 6525 6322 6550 6590
subst 6318 6322 6174 6524 6591
refl 532
law 6593
subst 6317 531 6174 6592 6594
subst 6170 6175 6164 6316 6595
subst 6169 532 6164 6596 6594
+ 6158 6219
+ 6155 6598
+ 6153 6599
+ 64 6600
+ 17 6601
+ 17 6179
+ 6183 6603
+ 6180 6604
+ 6178 6605
+ 6176 6606
+ 112 6607
= 6608 1
+ 17 6600
+ 64 6610
+ 112 6606
+ 6176 6612
= 6613 6195
= 6612 1
+ 17 6599
+ 6153 6616
+ 112 6605
+ 6178 6618
= 6619 6202
= 6618 1
+ 17 6598
+ 6155 6622
+ 112 6604
+ 6180 6624
= 6625 6209
= 6624 1
+ 6158 6220
+ 112 6603
+ 6183 6629
= 6630 6216
refl 6628
law 6632
subst 6631 6220 6160 6227 6633
+ 112 6216
+ 6183 113
= 6635 6636
spec 6224 6158 6225
spec 6637 6219 6638
subst 6627 6628 6161 6634 6639
refl 6623
law 6641
subst 6626 6622 6161 6640 6642
+ 112 6209
+ 6180 113
= 6644 6645
spec 6224 6155 6225
spec 6646 6598 6647
subst 6621 6623 6162 6643 6648
refl 6617
law 6650
subst 6620 6616 6162 6649 6651
+ 112 6202
+ 6178 113
= 6653 6654
spec 6224 6153 6225
spec 6655 6599 6656
subst 6615 6617 6163 6652 6657
refl 6611
law 6659
subst 6614 6610 6163 6658 6660
+ 112 6195
+ 6176 113
= 6662 6663
spec 6224 64 6225
spec 6664 6600 6665
subst 6609 6611 6164 6661 6666
= 6150 113
= 6149 1
* 1 112
+ 1 6670
+ 51 6671
* 6672 6219
* 5 127
+ 5 6674
+ 51 6675
* 6676 6603
= 6677 1
+ 6153 6346
+ 64 6679
+ 6219 6680
+ 6178 6348
+ 6176 6682
+ 6603 6683
= 6684 1
+ 6158 6154
+ 6155 6686
+ 6153 6687
+ 64 6688
+ 5 6689
+ 6183 6179
+ 6180 6691
+ 6178 6692
+ 6176 6693
+ 17 6694
= 6695 1
+ 5 6688
+ 64 6697
+ 17 6693
+ 6176 6699
= 6700 6195
= 6699 1
+ 5 6687
+ 6153 6703
+ 17 6692
+ 6178 6705
= 6706 6202
= 6705 1
+ 5 6686
+ 6155 6709
+ 17 6691
+ 6180 6711
= 6712 6209
+ 17 6216
+ 6183 25
= 6714 6715
spec 5769 6158 5770
spec 6716 6154 6717
refl 6710
law 6719
subst 6713 6709 6598 6718 6720
+ 17 6209
+ 6180 25
= 6722 6723
spec 5769 6155 5770
spec 6724 6686 6725
subst 6708 6710 6599 6721 6726
refl 6704
law 6728
subst 6707 6703 6599 6727 6729
+ 17 6202
+ 6178 25
= 6731 6732
spec 5769 6153 5770
spec 6733 6687 6734
subst 6702 6704 6600 6730 6735
refl 6698
law 6737
subst 6701 6697 6600 6736 6738
+ 17 6195
+ 6176 25
= 6740 6741
spec 5769 64 5770
spec 6742 6688 6743
subst 6696 6698 6601 6739 6744
+ 6154 6680
+ 5 6746
+ 6179 6683
+ 17 6748
= 6749 25
= 6748 1
+ 6154 6679
+ 64 6752
+ 6179 6682
+ 6176 6754
= 6755 6195
= 6754 1
+ 6154 6346
+ 6153 6758
+ 6179 6348
+ 6178 6760
= 6761 6202
= 6760 1
+ 6154 6158
+ 6155 6764
+ 6179 6183
+ 6180 6766
= 6767 6209
spec 6235 6158 6236
refl 6765
law 6770
subst 6768 6764 6686 6769 6771
+ 6179 6209
+ 6180 6233
= 6773 6774
+ 5338 8
+ 5338 1
+ 5 6777
= 6776 6778
all 6779
spec 34 6154 946
spec 6780 6155 6781
spec 6775 6158 6782
subst 6763 6765 6687 6772 6783
refl 6759
law 6785
subst 6762 6758 6687 6784 6786
+ 6179 6202
+ 6178 6233
= 6788 6789
spec 6780 6153 6781
spec 6790 6346 6791
subst 6757 6759 6688 6787 6792
refl 6753
law 6794
subst 6756 6752 6688 6793 6795
+ 6179 6195
+ 6176 6233
= 6797 6798
spec 6780 64 6781
spec 6799 6679 6800
subst 6751 6753 6689 6796 6801
refl 6747
law 6803
subst 6750 6746 6689 6802 6804
+ 6603 1
+ 17 6233
= 6806 6807
spec 5416 6154 5417
spec 6808 6680 6809
subst 6685 6747 6690 6805 6810
subst 6685 6690 6601 6745 6811
* 51 6219
* 6671 6219
+ 6813 6814
* 51 6603
* 6675 6603
+ 6816 6817
= 6818 1
+ 6219 6814
+ 6603 6817
= 6821 6806
= 6817 1
+ 6153 6158
+ 6554 6824
+ 6178 6183
+ 6556 6826
= 6827 1
+ 6155 6824
+ 64 6829
+ 6180 6826
+ 6176 6831
= 6832 6195
+ 6180 6202
+ 6178 6209
= 6834 6835
+ 6276 1
+ 5 6837
= 6279 6838
all 6839
spec 34 6155 946
spec 6840 6153 6841
spec 6836 6158 6842
refl 6830
law 6844
subst 6833 6829 6679 6843 6845
spec 6559 6824 6560
subst 6828 6830 6680 6846 6847
* 6670 6219
+ 6564 6849
* 5 6603
* 6674 6603
+ 6851 6852
= 6853 1
+ 6554 6849
+ 6556 6852
= 6856 6557
= 6852 1
* 6670 5
* 6670 6154
+ 6859 6860
* 6674 17
* 6674 6179
+ 6862 6863
= 6864 1
+ 6153 6860
+ 6178 6863
= 6867 6202
= 6863 1
* 112 6154
* 1 6870
* 127 6179
* 5 6872
= 6873 59
= 6872 1
* 433 112
* 6147 127
= 6877 6015
refl 6876
law 6879
subst 6878 433 6154 6575 6880
= 1 6877
* 6147 1
* 127 338
= 6883 6884
all 6037
spec 86 112 946
spec 6886 17 6887
spec 6885 112 6888
subst 6882 6876 6870 6889 6880
subst 6875 6876 6402 6881 6890
subst 6875 6402 6157 6416 6891
refl 6871
law 6893
subst 6874 6870 6157 6892 6894
* 6674 1
* 5 6023
= 6896 6897
spec 85 112 6020
spec 6898 6154 6899
subst 6869 6871 6158 6895 6900
refl 6866
law 6902
subst 6868 6860 6158 6901 6903
+ 1 6863
= 6864 6905
= 6862 1
* 1 148
* 5 146
= 6909 59
spec 6573 5 6574
refl 6908
law 6912
subst 6910 148 6152 6911 6913
spec 6898 5 6899
subst 6907 6908 6153 6914 6915
refl 6861
law 6917
subst 6906 6859 6153 6916 6918
subst 6865 6866 6824 6904 6919
* 6674 25
+ 6862 6896
= 6921 6922
* 17 449
* 6924 8
* 6924 5
* 6924 1
+ 6926 6927
= 6925 6928
all 6929
spec 74 6670 946
spec 6930 5 6931
spec 6923 6154 6932
subst 6858 6861 6824 6920 6933
refl 6855
law 6935
subst 6857 6849 6824 6934 6936
+ 1 6852
= 6853 6938
refl 6850
law 6940
subst 6939 6564 6554 6569 6941
subst 6854 6855 6825 6937 6942
* 6675 1
+ 59 6896
= 6944 6945
spec 79 6670 5590
spec 6946 6219 6947
subst 6823 6850 6825 6943 6948
subst 6823 6825 6680 6848 6949
refl 6820
law 6951
subst 6822 6814 6680 6950 6952
+ 1 6817
= 6818 6954
= 6816 1
* 51 6154
+ 217 6957
* 51 6179
+ 1572 6959
= 6960 1
+ 5 6957
+ 17 6959
= 6963 25
spec 56 6154 946
refl 6962
law 6966
subst 6964 6957 6154 6965 6967
+ 1 6959
= 6960 6969
spec 56 5 946
refl 6958
law 6972
subst 6970 217 5 6971 6973
subst 6961 6962 6219 6968 6974
* 51 25
+ 1572 55
= 6976 6977
* 51 8
+ 217 55
= 6979 6980
all 6981
spec 74 51 946
spec 6982 5 6983
spec 6978 6154 6984
subst 6956 6958 6219 6975 6985
refl 6815
law 6987
subst 6955 6813 6219 6986 6988
subst 6819 6820 6681 6953 6989
* 6676 1
+ 55 6944
= 6991 6992
spec 5682 6671 5683
spec 6993 6219 6994
subst 6678 6815 6681 6990 6995
subst 6678 6681 6601 6812 6996
* 6672 526
* 6676 6148
= 6999 6991
refl 6998
law 7001
subst 7000 526 6219 6579 7002
* 1 6148
= 6149 7004
= 746 1
+ 6671 51
+ 6675 51
= 7008 1
+ 51 6670
+ 1 7010
+ 5 216
+ 51 8
= 7012 7013
spec 34 1 946
spec 33 51 7015
spec 7014 6670 7016
+ 6670 51
+ 1 7018
+ 6674 51
+ 5 7020
= 7021 8
+ 6674 1
+ 1 6674
= 7023 7024
spec 15 6670 946
spec 7025 51 7026
refl 7019
law 7028
subst 7022 7018 7010 7027 7029
+ 6675 1
+ 5 7023
= 7031 7032
spec 22 6670 5459
spec 7033 51 7034
subst 7009 7019 7011 7030 7035
subst 7009 7011 6672 7017 7036
s 6671
= 1 7008
+ 6671 0
s 7040
+ 6675 0
s 7042
= 7043 193
add0 6671
law 7045
refl 7041
law 7047
subst 7044 7040 6671 7046 7048
addS 6671 0
law 7050
subst 7009 7041 7038 7049 7051
refl 7007
law 7053
subst 7039 7007 7038 7052 7054
= 746 193
= 648 1
* 6321 1
* 5659 5
= 7059 1
+ 55 338
+ 217 6377
= 7062 1
+ 1 338
+ 5 6377
= 7065 8
spec 6573 1 6574
refl 7064
law 7068
subst 7066 338 6670 7067 7069
+ 1 6377
= 7062 7071
refl 7061
law 7073
subst 7072 55 1 6082 7074
subst 7063 7064 6671 7070 7075
* 5659 1
+ 55 6023
= 7077 7078
spec 5682 112 5683
spec 7079 1 7080
subst 7060 7061 6671 7076 7081
= 648 64
refl 388
law 7084
subst 7083 383 6321 6547 7085
subst 7057 7058 6671 7082 7086
refl 525
law 7088
subst 7056 388 6671 7087 7089
subst 7006 7038 7007 7055 7090
subst 7006 7007 6672 7037 7091
refl 527
law 7093
subst 7005 525 6672 7092 7094
subst 6669 6998 6673 7003 7095
subst 6669 6673 6601 6997 7096
refl 528
law 7098
subst 6668 527 6601 7097 7099
subst 6151 6602 6164 6667 7100
subst 6151 6164 532 6597 7101
gen 7102
gen 7103
gen 7104
gen 7105
mp 537 6146 7106
intro 7107
imp 504 4855
all 7109
imp 7110 89
all 7111
imp 7112 89
imp 204 7113
all 7114
spec 7114 1 946
spec 92 1 946
mp 92 7116 7117
intro 7118
imp 387 4855
all 7120
imp 7121 89
all 7122
imp 7123 89
imp 464 7124
imp 7114 7125
all 7126
= 7 0
imp 7128 89
all 7129
imp 7130 89
imp 7131 515
all 7132
imp 7133 89
all 7134
imp 7135 89
imp 97 7136
ind 7114
* 6 112
s 7139
* 7140 1
* 237 0
s 7142
= 7141 7143
imp 7144 89
all 7145
imp 7146 89
imp 7131 7147
all 7148
spec 7134 0 946
spec 181 1 946
imp 97 186
imp 235 7152
= 745 17
imp 7154 89
all 7155
imp 7156 89
imp 108 1665
imp 7157 7158
all 7159
spec 125 193 946
spec 7160 0 7161
spec 7153 1 7162
mp 7131 7163 946
spec 97 1 946
mp 97 7164 7165
mp 180 7151 7166
intro 7167
dne 7168
intro 7169
gen 7170
mp 7149 7150 7171
intro 7172
intro 7173
mp 7137 7138 7174
spec 4028 5 4029
mp 102 7176 4031
mp 464 7177 946
mp 204 946 7178
= 7 641
imp 7180 89
all 7181
imp 7182 89
* 3508 17
s 7184
= 4865 7185
imp 7186 89
all 7187
imp 7188 89
imp 7183 7189
all 7190
imp 7191 89
all 7192
imp 7193 89
* 469 5
= 7195 5077
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
= 113 112
imp 7202 89
all 7203
imp 7204 89
* 594 5
= 7206 5088
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 4846 7213
imp 5016 7214
imp 3506 7215
imp 3503 7216
imp 3031 959
imp 329 7218
all 7219
* 765 5
s 5113
= 7221 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 464 7229
imp 3633 7230
imp 7220 7231
imp 3552 7232
all 7233
= 216 599
imp 7235 89
all 7236
imp 7237 89
imp 448 841
imp 329 7239
all 7240
* 798 5
* 2700 1
s 7243
= 7242 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 464 7251
imp 460 7252
imp 7241 7253
imp 7238 7254
all 7255
all 7256
spec 485 112 946
spec 7257 17 7258
spec 7234 17 7259
spec 7217 5 7260
mp 444 7261 946
mp 456 7262 946
spec 92 17 946
mp 7205 7263 7264
mp 820 7265 946
= 7 643
imp 7267 89
all 7268
imp 7269 89
* 5218 17
s 7271
= 5250 7272
imp 7273 89
all 7274
imp 7275 89
imp 7270 7276
all 7277
imp 7278 89
all 7279
imp 7280 89
= 7 869
imp 7282 89
all 7283
imp 7284 89
* 3777 1
* 3808 17
s 7287
= 7286 7288
imp 7289 89
all 7290
imp 7291 89
imp 7285 7292
all 7293
imp 7294 89
all 7295
imp 7296 89
* 127 7272
+ 7298 17
* 5218 7299
s 7300
= 5250 7301
imp 7302 89
all 7303
imp 7304 89
imp 7270 7305
all 7306
* 17 5077
+ 7308 1
spec 7295 7309 946
* 798 1
= 7311 5
imp 7312 89
all 7313
imp 7314 89
s 5328
* 4914 7316
* 112 7316
+ 7318 5
* 3508 7319
s 7320
= 1 7301
* 5218 1
s 7323
* 127 7324
+ 7325 1
* 5218 7326
s 7327
* 5220 7324
= 7328 7329
* 3808 1
s 7331
* 5 7332
+ 7333 1
* 3808 7334
s 7335
* 3808 5
s 7337
* 7338 7332
= 7336 7339
all 7340
spec 496 3508 946
spec 7341 112 7342
spec 7330 5 7343
refl 7321
law 7345
subst 7322 7321 7317 7344 7346
= 1 127
imp 7348 89
* 5220 7272
= 5250 7350
imp 7351 89
all 7352
imp 7353 89
* 3808 449
s 7355
= 7311 7356
imp 7357 89
all 7358
imp 7359 89
* 7356 5
= 7311 7361
imp 7362 89
all 7363
imp 7364 89
imp 7360 7365
= 5170 17
imp 7367 89
all 7368
imp 7369 89
= 5170 69
imp 7371 89
all 7372
imp 7373 89
imp 7370 7374
all 7375
* 193 251
s 7377
spec 349 7378 946
spec 7376 4914 7379
spec 7366 7316 7380
= 7 449
imp 7382 89
all 7383
imp 7384 89
= 7286 7356
imp 7386 89
all 7387
imp 7388 89
imp 5247 7389
spec 7390 1 946
spec 209 127 4798
spec 352 1 946
spec 351 127 7393
mp 7270 7394 946
mp 2864 7392 7395
mp 7349 7396 946
mp 7385 7391 7397
mp 5254 7381 7398
mp 7354 946 7399
intro 7400
* 3808 112
s 7402
* 7356 7403
= 7286 7404
imp 7405 89
all 7406
imp 7407 89
subst 4264 1 127 946 4387
* 869 770
s 7410
* 7411 1
= 7412 5
imp 7413 89
all 7414
imp 7415 89
* 7316 4914
= 1 7350
* 5220 1
* 1 5220
= 7419 7420
spec 66 4914 946
spec 7421 7316 7422
refl 7317
law 7424
subst 7418 7317 7417 7423 7425
* 2670 1
= 7427 7272
imp 7428 89
all 7429
imp 7430 89
= 7412 7403
imp 7432 89
all 7433
imp 7434 89
* 7403 5
= 7412 7436
imp 7437 89
all 7438
imp 7439 89
imp 7435 7440
* 1005 803
s 7442
* 7443 1
= 7444 17
imp 7445 89
all 7446
imp 7447 89
= 7444 69
imp 7449 89
all 7450
imp 7451 89
imp 7448 7452
all 7453
spec 349 2641 946
spec 7454 7316 7455
spec 7441 4914 7456
* 2641 17
= 7458 7316
spec 7429 17 946
mp 7459 7460 946
intro 7461
mp 7431 7457 7462
subst 7416 7417 7317 7426 7463
subst 7408 127 1 7409 7464
mp 7354 946 7465
intro 7466
mp 7349 7401 7467
intro 7468
dne 7469
subst 7315 7317 7321 7347 7470
intro 7471
gen 7472
mp 7307 7310 7473
intro 7474
mp 7297 946 7475
intro 7476
gen 7477
mp 7198 946 7478
intro 7479
dne 7480
mp 7281 946 7481
intro 7482
gen 7483
mp 7201 7266 7484
intro 7485
dne 7486
mp 7194 946 7487
intro 7488
gen 7489
mp 7112 7179 7490
intro 7491
dne 7492
intro 7493
intro 7494
gen 7495
mp 7127 7175 7496
mp 7115 7119 7497
intro 7498
intro 7499
gen 7500
gen 7501
mp 524 7108 7502
intro 7503
s 148
* 17 7505
+ 7506 5
* 112 7507
s 7508
= 7509 1
* 17 17
* 5 7511
* 1 7512
* 1 17
+ 7514 6176
+ 7513 7515
+ 51 7516
s 433
* 7518 7505
= 1 7519
= 7519 1
+ 51 6176
+ 51 7514
* 7522 7523
+ 51 6154
+ 51 6152
* 7525 7526
= 7527 1
+ 7513 6176
+ 7523 7529
* 5 6157
+ 7531 6154
+ 7526 7532
= 7533 1
+ 7514 7529
+ 51 7535
+ 6152 7532
+ 51 7537
= 7538 216
+ 7531 1
+ 6152 7540
+ 6152 1
+ 7531 7542
= 7541 7543
+ 6177 8
+ 6177 1
+ 5 7546
= 7545 7547
all 7548
spec 34 7514 946
spec 7549 7513 7550
spec 7544 6176 7551
refl 7536
law 7553
subst 7539 7535 7516 7552 7554
+ 7526 1
+ 51 7542
= 7556 7557
+ 5678 1
= 7559 7013
all 7560
spec 23 51 946
spec 7561 7514 7562
spec 7558 7529 7563
subst 7534 7536 7517 7555 7564
* 51 7523
* 6176 7523
+ 7566 7567
* 51 7526
* 6154 7526
+ 7569 7570
= 7571 1
+ 7523 7567
+ 7526 7570
= 7574 7556
= 7570 1
+ 6176 7513
+ 6154 1
+ 1 6154
= 7578 7579
spec 15 6176 946
spec 7580 7513 7581
* 6176 7514
+ 6474 7583
* 6154 51
* 6154 6152
+ 7585 7586
= 7587 1
+ 6176 7583
+ 6154 7586
= 7590 7578
= 7586 1
* 1 7511
* 5 7593
* 5 6156
* 17 7595
= 7596 1
* 64 7511
spec 6483 7511 6484
* 59 7511
* 69 6156
* 1 6156
= 7601 7602
= 70 7514
spec 66 5 946
spec 7604 1 7605
refl 7600
law 7607
subst 7603 59 64 7606 7608
= 1 7601
* 148 1
* 112 59
= 7611 7612
all 7613
spec 86 5 946
spec 7614 1 7615
spec 84 7511 7616
subst 7610 7600 7594 7617 7608
subst 7597 7600 7598 7609 7618
subst 7597 7598 7513 7599 7619
* 17 7514
* 5 7621
* 112 6152
* 17 7623
= 7624 70
= 7623 1
* 7514 17
* 6152 1
* 5 338
= 7628 7629
spec 85 17 6020
spec 7630 17 7631
* 70 17
* 148 112
= 7634 6670
= 338 6670
spec 66 17 946
spec 7636 1 7637
refl 7633
law 7639
subst 7635 70 7514 7638 7640
= 1 7634
spec 6413 1 6414
spec 7613 17 7643
subst 7642 7633 7621 7644 7640
subst 7626 7633 7627 7641 7645
subst 7626 7627 7593 7632 7646
refl 7622
law 7648
subst 7625 7621 7593 7647 7649
* 17 338
= 6501 7651
spec 7614 17 7615
spec 7652 7514 7653
subst 7592 7622 7594 7650 7654
subst 7592 7594 7513 7620 7655
refl 7589
law 7657
subst 7591 7583 7513 7656 7658
+ 1 7586
= 7587 7660
spec 53 6176 946
refl 7584
law 7663
subst 7661 6474 6176 7662 7664
subst 7588 7589 7577 7659 7665
* 6154 216
+ 7585 6501
= 7667 7668
* 6179 8
* 6179 5
+ 7671 6407
= 7670 7672
all 7673
spec 74 6176 946
spec 7674 51 7675
spec 7669 7514 7676
subst 7576 7584 7577 7666 7677
subst 7576 7577 7529 7582 7678
refl 7573
law 7680
subst 7575 7567 7529 7679 7681
+ 1 7570
= 7571 7683
= 7569 1
* 51 51
* 51 7514
+ 7686 7687
* 51 6152
+ 7686 7689
= 7690 1
+ 51 7687
+ 51 7689
= 7693 216
spec 56 7514 946
refl 7692
law 7696
subst 7694 7687 7514 7695 7697
+ 1 7689
= 7690 7699
spec 56 51 946
refl 7688
law 7702
subst 7700 7686 51 7701 7703
subst 7691 7692 7523 7698 7704
* 51 216
+ 7686 55
= 7706 7707
spec 6982 51 6983
spec 7708 7514 7709
subst 7685 7688 7523 7705 7710
refl 7568
law 7712
subst 7684 7566 7523 7711 7713
subst 7572 7573 7530 7682 7714
* 7525 1
+ 55 6501
= 7716 7717
spec 5682 6176 5683
spec 7718 7523 7719
subst 7528 7568 7530 7715 7720
subst 7528 7530 7517 7565 7721
* 7522 487
* 7525 7505
= 7724 7716
= 7505 1
+ 7514 51
+ 1 6152
= 7542 7728
spec 15 7514 946
spec 7729 51 7730
s 7514
+ 6152 51
= 1 7733
= 7733 1
+ 7514 0
s 7736
+ 6152 0
s 7738
= 7739 193
add0 7514
law 7741
refl 7737
law 7743
subst 7740 7736 7514 7742 7744
addS 7514 0
law 7746
subst 7735 7737 7732 7745 7747
refl 7727
law 7749
subst 7734 7727 7732 7748 7750
= 7505 193
refl 487
law 7753
subst 7752 70 7514 7638 7754
subst 7726 7732 7727 7751 7755
subst 7726 7727 7523 7731 7756
refl 7723
law 7758
subst 7725 487 7523 7757 7759
* 1 7505
= 7519 7761
= 7518 1
+ 6176 51
spec 7580 51 7581
s 6176
+ 6154 51
= 1 7767
= 7767 1
+ 6176 0
s 7770
+ 6154 0
s 7772
= 7773 193
add0 6176
law 7775
refl 7771
law 7777
subst 7774 7770 6176 7776 7778
addS 6176 0
law 7780
subst 7769 7771 7766 7779 7781
refl 7764
law 7783
subst 7768 7764 7766 7782 7784
= 7518 193
spec 7636 5 7637
refl 492
law 7788
subst 7786 69 6176 7787 7789
subst 7763 7766 7764 7785 7790
subst 7763 7764 7522 7765 7791
refl 493
law 7793
subst 7762 492 7522 7792 7794
subst 7521 7723 7524 7760 7795
subst 7521 7524 7517 7722 7796
subst 7520 493 7517 7797 7794
+ 7516 51
+ 6152 6154
+ 7531 7800
+ 7801 51
= 7802 1
+ 51 7515
+ 7513 7804
+ 7531 216
+ 51 7540
= 7806 7807
* 17 6182
+ 7809 8
+ 7809 1
+ 5 7811
= 7810 7812
all 7813
spec 34 7513 946
spec 7814 51 7815
spec 7808 7515 7816
+ 7515 51
+ 7513 7818
+ 7800 51
+ 7531 7820
= 7821 7540
= 7820 1
+ 7514 7522
+ 6152 216
= 7825 7557
spec 7549 51 7550
spec 7826 6176 7827
+ 7514 7764
+ 6152 7767
= 7830 7542
refl 7829
law 7832
subst 7831 7764 7522 7765 7833
+ 7800 1
+ 6152 7578
= 7835 7836
+ 6177 5
+ 7838 1
= 7839 7545
all 7840
spec 23 7514 946
spec 7841 6176 7842
spec 7837 51 7843
subst 7823 7829 7824 7834 7844
subst 7823 7824 7804 7828 7845
refl 7819
law 7847
subst 7822 7818 7804 7846 7848
+ 7801 1
+ 7531 7835
= 7850 7851
+ 7809 5
+ 7853 1
= 7854 7810
all 7855
spec 23 7513 946
spec 7856 7515 7857
spec 7852 51 7858
subst 7803 7819 7805 7849 7859
subst 7803 7805 7517 7817 7860
s 7516
= 1 7802
+ 7516 0
s 7864
+ 7801 0
s 7866
= 7867 193
add0 7516
law 7869
refl 7865
law 7871
subst 7868 7864 7516 7870 7872
addS 7516 0
law 7874
subst 7803 7865 7862 7873 7875
refl 7799
law 7877
subst 7863 7799 7862 7876 7878
= 7509 193
= 7508 1
* 1 6176
+ 7882 5
+ 1 7883
* 17 7884
* 5 6154
+ 7886 17
+ 5 7887
* 112 7888
= 7889 1
* 17 7883
+ 70 7891
* 112 7887
+ 148 7893
= 7894 1
+ 7514 7891
+ 6152 7893
= 7897 7542
= 7893 1
* 17 7882
+ 7900 69
* 112 7886
+ 7902 433
= 7903 1
+ 7513 69
+ 7531 433
= 7906 7540
refl 7905
law 7908
subst 7907 69 6176 7787 7909
+ 1 433
= 7903 7911
= 7902 1
* 17 6176
* 1 7914
* 5 6870
= 7916 59
= 6870 1
* 6176 17
spec 7652 17 7653
* 69 17
= 6876 6670
refl 7921
law 7923
subst 7922 69 6176 7787 7924
= 1 6876
* 433 1
* 112 70
= 7927 7928
spec 6413 5 6414
spec 7929 17 7930
subst 7926 7921 7914 7931 7924
subst 7918 7921 7919 7925 7932
subst 7918 7919 7512 7920 7933
refl 7915
law 7935
subst 7917 7914 7512 7934 7936
* 7514 6176
spec 7630 6176 7631
* 70 6176
* 148 6154
= 7941 6155
refl 7940
law 7943
subst 7942 70 7514 7638 7944
= 1 7941
spec 7613 6176 7643
subst 7946 7940 7900 7947 7944
subst 7913 7940 7938 7945 7948
subst 7913 7938 7915 7939 7949
subst 7913 7915 7513 7937 7950
refl 7901
law 7952
subst 7912 7900 7513 7951 7953
subst 7904 7905 7529 7910 7954
+ 7886 1
* 112 7956
+ 7902 338
= 7957 7958
spec 6380 7882 6381
spec 7959 5 7960
subst 7899 7901 7529 7955 7961
refl 7896
law 7963
subst 7898 7891 7529 7962 7964
+ 1 7893
= 7894 7966
refl 7892
law 7968
subst 7967 70 7514 7638 7969
subst 7895 7896 7535 7965 7970
spec 6380 1 6381
spec 5526 7883 7972
subst 7890 7892 7535 7971 7973
subst 7890 7535 7516 7552 7974
= 7508 338
= 7507 1
+ 7883 1
+ 7887 5
= 7979 1
+ 7882 13
+ 7886 8
+ 5 7956
= 7982 7983
* 17 6179
+ 7985 8
+ 7985 1
+ 5 7987
= 7986 7988
all 7989
spec 34 7882 946
spec 7990 1 7991
spec 7984 5 7992
+ 7882 8
+ 7886 18
= 7995 7956
refl 7994
law 7997
subst 7996 8 13 5727 7998
+ 7887 1
+ 7886 25
= 8000 8001
+ 7985 5
+ 8003 1
= 8004 7986
all 8005
spec 23 7882 946
spec 8006 5 8007
spec 8002 1 8008
subst 7980 7994 7981 7999 8009
subst 7980 7981 7884 7993 8010
= 7507 13
= 7506 1
* 5 7523
* 17 7526
= 8015 1
+ 5 7882
spec 4824 7882 4825
* 5 7514
+ 5510 8019
* 17 6152
+ 5513 8021
= 8022 1
+ 5 8019
+ 17 8021
= 8025 25
= 8021 1
* 64 17
spec 6483 17 6484
* 59 17
* 69 112
= 8031 6670
refl 8030
law 8033
subst 8032 59 64 7606 8034
= 1 8031
spec 84 17 7616
subst 8036 8030 8019 8037 8034
subst 8027 8030 8028 8035 8038
subst 8027 8028 7882 8029 8039
refl 8024
law 8041
subst 8026 8019 7882 8040 8042
+ 1 8021
= 8022 8044
refl 8020
law 8046
subst 8045 5510 5 5536 8047
subst 8023 8024 8017 8043 8048
spec 5543 7514 5544
subst 8016 8020 8017 8049 8050
subst 8016 8017 7883 8018 8051
= 7506 70
refl 488
law 8054
subst 8053 487 7523 7757 8055
subst 8013 8014 7883 8052 8056
refl 489
law 8058
subst 8012 488 7883 8057 8059
subst 7977 7978 7884 8011 8060
refl 490
law 8062
subst 7976 489 7884 8061 8063
subst 7881 7885 7516 7975 8064
refl 491
law 8066
subst 7880 490 7516 8065 8067
subst 7510 7862 7799 7879 8068
subst 7510 7799 7517 7861 8069
subst 7510 7517 493 7798 8070
gen 8071
gen 8072
gen 8073
mp 497 7504 8074
intro 8075
* 1696 5
* 2641 1
s 8078
= 8077 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
= 58 449
imp 8087 89
all 8088
spec 3505 193 946
spec 320 1 946
mp 320 8090 8091
= 113 127
imp 8093 89
all 8094
imp 8095 89
imp 715 186
imp 3344 8097
spec 7160 17 7161
spec 8098 112 8099
+ 193 5
= 8101 17
spec 502 5 946
+ 6 17
= 8104 1
+ 51 13
+ 168 5
= 1 8107
= 8107 1
+ 51 17
+ 8110 5
= 8111 1
+ 51 18
= 8113 216
refl 7013
law 8115
subst 8114 8 13 5727 8116
+ 8110 1
+ 51 25
= 8118 8119
spec 7561 5 7562
spec 8120 1 8121
subst 8112 7013 8106 8117 8122
= 8107 13
= 168 1
+ 5 51
spec 4824 51 4825
+ 17 51
= 1 8128
= 8128 1
+ 5 0
s 8131
+ 17 0
s 8133
= 8134 193
add0 5
law 8136
refl 8132
law 8138
subst 8135 8131 5 8137 8139
addS 5 0
law 8141
subst 8130 8132 6 8140 8142
refl 8126
law 8144
subst 8129 8126 6 8143 8145
subst 8125 8126 5678 8127 8146
refl 7
law 8148
subst 8124 6 5678 8147 8149
subst 8109 7559 8106 8123 8150
subst 8108 7 8106 8151 8149
+ 216 5
spec 7561 1 7562
spec 7560 5 8154
= 8104 42
= 6 1
+ 1 51
spec 15 1 946
spec 14 51 8159
= 1 8126
= 8126 1
+ 1 0
s 8163
= 8132 193
add0 1
law 8166
refl 8164
law 8168
subst 8165 8163 1 8167 8169
addS 1 0
law 8171
subst 8162 8164 193 8170 8172
refl 8158
law 8174
subst 8161 8158 193 8173 8175
subst 8157 8158 216 8160 8176
refl 8101
law 8178
subst 8156 193 216 8177 8179
subst 8105 8153 8106 8155 8180
subst 8105 8106 7 8152 8181
subst 8105 7 17 946 8182
mp 8102 8103 8183
intro 8184
mp 504 8100 8185
mp 8096 8186 946
mp 4846 8092 8187
* 3655 5
s 7427
= 8189 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
all 8195
imp 8196 89
* 1696 1
* 1695 1695
* 1695 8199
s 8200
= 8198 8201
imp 8202 89
all 8203
= 216 1695
imp 8205 89
all 8206
imp 8207 89
spec 431 465 946
= 216 648
imp 8210 89
all 8211
imp 8212 89
imp 329 8213
imp 5024 8214
spec 336 168 946
spec 8215 449 8216
mp 5020 8217 5055
mp 3552 8218 946
mp 8208 8209 8219
* 643 770
s 8221
* 8222 5
s 7412
= 8223 8224
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
* 641 17
* 641 3654
* 8232 8233
+ 8234 5
* 3655 8235
= 8236 8190
imp 8237 89
all 8238
imp 8239 89
* 383 5
* 383 1695
* 8241 8242
+ 8243 1
spec 8229 8244 946
* 1696 8244
* 2641 8243
s 8247
= 8246 8248
spec 8238 8243 946
= 8236 1
* 1696 8243
+ 8252 8198
* 3655 8234
+ 8254 8189
= 8255 1
+ 8252 8201
* 3654 3654
* 3654 8258
s 8259
+ 8254 8260
= 8261 1
* 593 8243
s 8263
+ 8252 8264
* 2554 8234
s 8266
+ 8254 8267
= 8268 1
+ 1696 593
* 8270 8243
s 8271
+ 3655 2554
* 8273 8234
s 8274
* 1 8234
s 8276
= 8275 8277
= 1 2670
= 2670 1
+ 383 168
* 8281 251
s 8282
+ 641 383
* 8284 599
s 8285
= 8286 1
+ 1695 593
s 8288
= 1 8273
+ 3655 1
+ 3654 1
s 8292
= 8291 8293
spec 11 1695 946
spec 8294 593 8295
refl 8270
law 8297
subst 8290 8270 8289 8296 8298
= 8286 193
* 8284 1
+ 651 388
= 8301 8302
+ 643 5
* 8304 1
+ 4260 59
= 8305 8306
all 8307
spec 80 383 946
spec 8308 168 8309
spec 8303 251 8310
refl 8283
law 8312
subst 8300 8282 8288 8311 8313
subst 8287 8289 8270 8299 8314
* 1 599
s 8316
= 2670 8317
+ 383 17
s 8319
= 1 8284
addS 383 17
law 8322
refl 8281
law 8324
subst 8321 8281 8320 8323 8325
= 643 193
+ 641 112
= 1 8328
refl 8319
law 8330
subst 8329 8319 127 946 8331
refl 641
law 8333
subst 8327 127 8319 8332 8334
subst 5690 8320 8281 8326 8335
refl 2641
law 8337
subst 8318 641 8281 8336 8338
subst 8280 8283 8270 8315 8339
subst 8279 2641 8270 8340 8338
refl 8272
law 8342
subst 8278 8270 2641 8341 8343
+ 8252 8263
s 8345
+ 8254 8266
s 8347
= 8348 193
= 1 8274
* 8273 1
* 3655 1
* 2554 1
+ 8352 8353
= 8351 8354
+ 8222 5
* 8356 1
* 8222 1
+ 8358 59
= 8357 8359
all 8360
spec 80 1696 946
spec 8361 593 8362
spec 8355 8243 8363
refl 8271
law 8365
subst 8350 8271 8345 8364 8366
refl 8346
law 8368
subst 8349 8345 8271 8367 8369
addS 8252 8263
law 8371
subst 8269 8346 8272 8370 8372
subst 8269 8272 8248 8344 8373
+ 8254 193
= 8261 8375
= 1 8266
= 8266 1
* 168 8241
* 251 8242
* 8379 8380
* 599 8233
* 1 8382
= 8383 8259
* 383 8232
= 1 8385
= 8385 1
* 168 5
* 383 8388
* 383 17
* 641 8390
= 8391 651
refl 8389
law 8393
subst 8392 8388 251 946 8394
+ 7886 6152
+ 6176 8396
+ 5 8397
= 1 8391
= 8391 1
+ 5 6176
* 6321 8401
* 5659 6159
= 8403 1
+ 8401 8396
+ 6159 1
+ 17 7578
= 8406 8407
spec 5416 6176 5417
spec 8408 8396 8409
* 51 8401
* 112 8401
+ 8411 8412
* 51 6159
* 127 6159
+ 8414 8415
= 8416 1
+ 8401 8412
+ 6159 8415
= 8419 8406
= 8415 1
+ 6152 7886
+ 1 6177
= 7546 8423
spec 15 6152 946
spec 8424 7886 8425
* 112 6176
+ 148 8427
* 127 6154
+ 146 8429
= 8430 1
+ 6152 8427
+ 6177 8429
= 8433 7546
= 8429 1
* 5 433
* 17 6147
= 8437 70
refl 8436
law 8439
subst 8438 433 6154 6575 8440
* 6152 17
* 6177 1
* 17 6023
= 8443 8444
spec 7614 112 7615
spec 8445 17 8446
* 148 17
* 146 112
= 8449 6670
refl 8448
law 8451
subst 8450 148 6152 6911 8452
= 1 8449
* 146 1
* 127 70
= 8455 8456
spec 6886 5 6887
spec 8457 17 8458
subst 8454 8448 8427 8459 8452
subst 8435 8448 8442 8453 8460
subst 8435 8442 8436 8447 8461
subst 8435 8436 7886 8441 8462
refl 8432
law 8464
subst 8434 8427 7886 8463 8465
+ 1 8429
= 8430 8467
refl 8428
law 8469
subst 8468 148 6152 6911 8470
subst 8431 8432 8422 8466 8471
* 127 25
+ 146 6023
= 8473 8474
* 449 8
+ 6025 5675
= 8476 8477
all 8478
spec 74 112 946
spec 8479 5 8480
spec 8475 6176 8481
subst 8421 8428 8422 8472 8482
subst 8421 8422 8396 8426 8483
refl 8418
law 8485
subst 8420 8412 8396 8484 8486
+ 1 8415
= 8416 8488
= 8414 1
* 51 6176
+ 217 8491
+ 1572 6957
= 8493 1
+ 5 8491
+ 17 6957
= 8496 25
spec 56 6176 946
refl 8495
law 8499
subst 8497 8491 6176 8498 8500
+ 1 6957
= 8493 8502
refl 8492
law 8504
subst 8503 217 5 6971 8505
subst 8494 8495 8401 8501 8506
spec 6978 6176 6984
subst 8490 8492 8401 8507 8508
refl 8413
law 8510
subst 8489 8411 8401 8509 8511
subst 8417 8418 8405 8487 8512
spec 7079 8401 7080
subst 8404 8413 8405 8513 8514
subst 8404 8405 8398 8410 8515
* 6321 8388
* 5659 8390
= 8518 7077
= 8390 1
* 8110 5
* 6321 17
= 8522 1
+ 217 69
+ 1572 433
= 8525 1
+ 5 69
+ 17 433
= 8528 25
refl 8527
law 8530
subst 8529 69 6176 7787 8531
= 8525 7911
refl 8524
law 8534
subst 8533 217 5 6971 8535
subst 8526 8527 8401 8532 8536
= 7058 7061
spec 5682 17 5683
spec 8538 5 8539
subst 8523 8524 8401 8537 8540
= 8390 7514
= 383 1
spec 3148 51 3149
= 1 6529
= 6529 1
= 6534 193
add0 17
law 8548
refl 8134
law 8550
subst 8547 8133 17 8549 8551
addS 17 0
law 8553
subst 8546 8134 168 8552 8554
refl 8128
law 8556
subst 8545 8128 168 8555 8557
subst 8543 8128 8110 8544 8558
refl 8388
law 8560
subst 8542 168 8110 8559 8561
subst 8520 8521 8401 8541 8562
refl 8517
law 8564
subst 8519 8388 8401 8563 8565
* 1 8390
= 8391 8567
subst 8568 383 6321 6547 8394
subst 8400 8517 8402 8566 8569
subst 8400 8402 8398 8516 8570
subst 8399 8389 8398 8571 8394
+ 5 6152
* 8110 8573
+ 17 6177
* 6321 8575
= 8576 1
+ 6176 7886
+ 8573 8578
+ 6154 7985
+ 8575 8580
= 8581 1
+ 6152 8578
+ 5 8583
+ 6177 8580
+ 17 8585
= 8586 25
= 8585 1
+ 6176 8422
+ 6177 7985
+ 6154 8590
= 8591 7578
refl 8589
law 8593
subst 8592 8422 8396 8426 8594
+ 6177 7578
+ 6154 7546
= 8596 8597
+ 6292 8
+ 6292 1
+ 5 8600
= 8599 8601
all 8602
spec 34 6152 946
spec 8603 6176 8604
spec 8598 7886 8605
subst 8588 8589 8397 8595 8606
refl 8584
law 8608
subst 8587 8583 8397 8607 8609
+ 8575 1
+ 17 7546
= 8611 8612
spec 5416 6152 5417
spec 8613 8578 8614
subst 8582 8584 8398 8610 8615
* 51 8573
* 17 8573
+ 8617 8618
* 51 8575
* 112 8575
+ 8620 8621
= 8622 1
+ 8573 8618
+ 8575 8621
= 8625 8611
= 8621 1
+ 69 8021
* 112 6177
+ 433 8629
= 8630 1
+ 6176 8021
+ 6154 8629
= 8633 7578
= 8629 1
* 6176 112
spec 7652 112 7653
* 433 127
= 8638 6015
refl 8031
law 8640
subst 8639 69 6176 7787 8641
= 1 8638
spec 7929 112 7930
subst 8643 8031 8021 8644 8641
subst 8635 8031 8636 8642 8645
subst 8635 8636 7886 8637 8646
refl 8632
law 8648
subst 8634 8021 7886 8647 8649
+ 1 8629
= 8630 8651
refl 8628
law 8653
subst 8652 69 6176 7787 8654
subst 8631 8632 8578 8650 8655
* 112 25
+ 433 338
= 8657 8658
spec 6380 5 6381
spec 8659 6152 8660
subst 8627 8628 8578 8656 8661
refl 8624
law 8663
subst 8626 8618 8578 8662 8664
+ 1 8621
= 8622 8666
= 8620 1
+ 217 7689
* 51 6177
+ 1572 8670
= 8671 1
+ 5 7689
+ 17 8670
= 8674 25
spec 56 6152 946
refl 8673
law 8677
subst 8675 7689 6152 8676 8678
+ 1 8670
= 8671 8680
refl 8669
law 8682
subst 8681 217 5 6971 8683
subst 8672 8673 8573 8679 8684
spec 6978 6152 6984
subst 8668 8669 8573 8685 8686
refl 8619
law 8688
subst 8667 8617 8573 8687 8689
subst 8623 8624 8579 8665 8690
spec 8538 8573 8539
subst 8577 8619 8579 8691 8692
subst 8577 8579 8398 8616 8693
* 8110 8241
* 6321 8232
= 8696 7058
= 8232 1
* 6321 5
* 5659 17
= 8700 1
+ 217 148
+ 1572 146
= 8703 1
+ 5 148
+ 17 146
= 8706 25
refl 8705
law 8708
subst 8707 148 6152 6911 8709
+ 1 146
= 8703 8711
refl 8702
law 8713
subst 8712 217 5 6971 8714
subst 8704 8705 8573 8710 8715
spec 7079 5 7080
subst 8701 8702 8573 8716 8717
= 8232 7514
refl 8241
law 8720
subst 8719 383 6321 6547 8721
subst 8698 8699 8573 8718 8722
refl 8695
law 8724
subst 8697 8241 8573 8723 8725
* 1 8232
= 8385 8727
refl 8379
law 8729
subst 8728 168 8110 8559 8730
subst 8387 8695 8574 8726 8731
subst 8387 8574 8398 8694 8732
subst 8387 8398 8389 8572 8733
subst 8387 8389 1695 8395 8734
subst 8386 8379 1695 8735 8730
* 3654 1
= 8737 8259
= 1 8382
= 8382 1
* 251 383
* 8741 1695
* 599 641
* 8743 3654
* 1 3654
= 8744 8745
* 599 1
= 8747 8316
spec 66 251 946
spec 8748 383 8749
refl 8742
law 8751
subst 8746 8741 1695 8750 8752
= 1 8744
* 8743 1
* 599 651
= 8755 8756
* 770 5
* 8758 1
* 770 59
= 8759 8760
all 8761
spec 86 251 946
spec 8762 383 8763
spec 8757 1695 8764
subst 8754 8742 8380 8765 8752
subst 8740 8742 8199 8753 8766
refl 8380
law 8768
subst 8739 8380 8199 8767 8769
refl 8200
law 8771
subst 8738 8199 8380 8770 8772
subst 8384 1695 8379 8736 8773
* 8232 1
* 2554 8775
* 8385 8747
= 8776 8777
* 2600 59
* 770 1
* 648 8780
= 8779 8781
all 8782
* 4256 59
* 1065 70
= 8784 8785
all 8786
all 8787
spec 439 168 946
spec 8788 251 8789
spec 8783 8241 8790
spec 8778 8242 8791
subst 8378 8381 8200 8774 8792
refl 8263
law 8794
subst 8377 8263 8200 8793 8795
refl 8257
law 8797
subst 8376 8200 8263 8796 8798
subst 8262 8265 8248 8374 8799
+ 8254 1
= 8255 8801
refl 8253
law 8803
subst 8802 8198 8201 946 8804
subst 8256 8257 8248 8800 8805
+ 8234 1
* 3655 8807
+ 8254 8352
= 8808 8809
* 8222 8
+ 8223 8358
= 8811 8812
all 8813
spec 74 1696 946
spec 8814 8243 8815
spec 8810 1 8816
subst 8251 8253 8248 8806 8817
mp 8249 8250 8818
intro 8819
mp 8240 8245 8820
intro 8821
mp 8231 946 8822
intro 8823
gen 8824
mp 8204 8220 8825
intro 8826
dne 8827
mp 8197 946 8828
intro 8829
gen 8830
mp 8089 8188 8831
intro 8832
dne 8833
mp 8086 946 8834
intro 8835
gen 8836
mp 463 946 8837
intro 8838
dne 8839
intro 8840
intro 8841
intro 8842
intro 8843
gen 8844
gen 8845
gen 8846
gen 8847
mp 486 8076 8848
intro 8849
* 6147 69
= 8851 1
* 112 83
* 112 69
* 127 8854
= 8855 1
* 112 6482
* 146 148
= 1 8858
spec 8457 70 8458
refl 435
law 8861
subst 8859 435 8857 8860 8862
= 8855 6023
= 8854 1
* 17 148
= 1 8866
= 8866 1
= 8866 70
refl 6482
law 8870
subst 8869 70 7514 7638 8871
subst 8868 8019 7882 8040 8872
subst 8867 6482 7882 8873 8871
* 17 64
= 8427 1
* 1 69
= 8436 59
refl 8877
law 8879
subst 8878 69 6176 7787 8880
* 7514 5
spec 7630 5 7631
* 70 5
= 8448 7514
refl 8884
law 8886
subst 8885 70 7514 7638 8887
= 1 8448
spec 7613 5 7643
subst 8889 8884 8875 8890 8887
subst 8876 8884 8882 8888 8891
subst 8876 8882 8877 8883 8892
subst 8876 8877 7882 8881 8893
= 8854 338
refl 83
law 8896
subst 8895 59 64 7606 8897
subst 8865 8875 7882 8894 8898
subst 8865 7882 6482 8874 8899
refl 8853
law 8901
subst 8864 83 6482 8900 8902
subst 8856 8857 435 8863 8903
spec 6885 59 6888
subst 8852 8853 435 8904 8905
gen 8906
gen 8907
gen 8908
gen 8909
mp 440 8850 8910
intro 8911
spec 422 1 946
mp 329 8913 946
* 168 1
* 17 7511
s 8916
= 8915 8917
imp 8918 89
all 8919
imp 8920 89
s 59
* 6 8922
= 8923 426
spec 8919 8922 946
s 64
* 193 8926
* 1 1
* 1 8928
s 8929
= 8927 8930
subst 2029 5 193 946 2031
* 6 5
s 8933
* 264 8934
= 8935 1
+ 8928 8929
+ 8928 8937
+ 8928 8938
+ 1 8939
+ 1 8940
+ 1 8941
+ 51 8942
+ 51 8943
* 193 193
* 193 8945
s 8946
* 6 6
* 6 8948
s 8949
= 1 8950
= 8950 1
+ 8943 51
+ 424 425
+ 424 8954
+ 424 8955
+ 5 8956
+ 5 8957
+ 5 8958
+ 51 8959
+ 8960 51
= 8961 1
+ 8942 51
+ 51 8963
+ 8959 51
+ 51 8965
= 8966 216
= 8965 1
+ 51 8941
+ 1 8969
spec 7014 8941 7016
+ 8941 51
+ 1 8972
+ 8958 51
+ 5 8974
= 8975 8
= 8974 1
+ 51 8940
+ 1 8978
spec 7014 8940 7016
+ 8940 51
+ 1 8981
+ 8957 51
+ 5 8983
= 8984 8
= 8983 1
+ 51 8939
+ 1 8987
spec 7014 8939 7016
+ 8939 51
+ 1 8990
+ 8956 51
+ 5 8992
= 8993 8
= 8992 1
+ 51 8938
+ 8928 8996
+ 424 216
+ 424 1
+ 51 8999
= 8998 9000
+ 7511 8
+ 7511 1
+ 5 9003
= 9002 9004
all 9005
spec 34 8928 946
spec 9006 51 9007
spec 9001 8938 9008
+ 8938 51
+ 8928 9010
+ 8955 51
+ 424 9012
= 9013 8999
= 9012 1
+ 51 8937
+ 8928 9016
spec 9001 8937 9008
+ 8937 51
+ 8928 9019
+ 8954 51
+ 424 9021
= 9022 8999
= 9021 1
+ 51 8929
+ 8928 9025
spec 9001 8929 9008
+ 8929 51
+ 8928 9028
+ 425 51
+ 424 9030
= 9031 8999
+ 425 1
+ 1 425
= 9033 9034
spec 15 8929 946
spec 9035 51 9036
refl 9029
law 9038
subst 9032 9028 9025 9037 9039
+ 8954 1
+ 424 9033
= 9041 9042
+ 7511 5
+ 9044 1
= 9045 9002
all 9046
spec 23 8928 946
spec 9047 8929 9048
spec 9043 51 9049
subst 9024 9029 9026 9040 9050
subst 9024 9026 9016 9027 9051
refl 9020
law 9053
subst 9023 9019 9016 9052 9054
+ 8955 1
+ 424 9041
= 9056 9057
spec 9047 8937 9048
spec 9058 51 9059
subst 9015 9020 9017 9055 9060
subst 9015 9017 8996 9018 9061
refl 9011
law 9063
subst 9014 9010 8996 9062 9064
+ 8956 1
+ 424 9056
= 9066 9067
spec 9047 8938 9048
spec 9068 51 9069
subst 8995 9011 8997 9065 9070
subst 8995 8997 8987 9009 9071
refl 8991
law 9073
subst 8994 8990 8987 9072 9074
+ 8957 1
+ 5 9066
= 9076 9077
spec 22 8939 5459
spec 9078 51 9079
subst 8986 8991 8988 9075 9080
subst 8986 8988 8978 8989 9081
refl 8982
law 9083
subst 8985 8981 8978 9082 9084
+ 8958 1
+ 5 9076
= 9086 9087
spec 22 8940 5459
spec 9088 51 9089
subst 8977 8982 8979 9085 9090
subst 8977 8979 8969 8980 9091
refl 8973
law 9093
subst 8976 8972 8969 9092 9094
+ 8959 1
+ 5 9086
= 9096 9097
spec 22 8941 5459
spec 9098 51 9099
subst 8968 8973 8970 9095 9100
subst 8968 8970 8943 8971 9101
refl 8964
law 9103
subst 8967 8963 8943 9102 9104
+ 8960 1
+ 51 9096
= 9106 9107
spec 7561 8942 7562
spec 9108 51 9109
subst 8962 8964 8944 9105 9110
s 8943
= 1 8961
+ 8943 0
s 9114
+ 8960 0
s 9116
= 9117 193
add0 8943
law 9119
refl 9115
law 9121
subst 9118 9114 8943 9120 9122
addS 8943 0
law 9124
subst 8962 9115 9112 9123 9125
refl 8953
law 9127
subst 9113 8953 9112 9126 9128
= 8950 193
= 8949 1
+ 1 8928
+ 1 9132
+ 51 9133
* 216 9134
+ 5 424
+ 5 9136
+ 51 9137
* 5678 9138
= 9139 1
+ 1 8938
+ 9134 9141
+ 5 8955
+ 9138 9143
= 9144 1
+ 9133 9141
+ 51 9146
+ 9137 9143
+ 51 9148
= 9149 216
= 9148 1
+ 9132 9141
+ 1 9152
+ 9136 9143
+ 5 9154
= 9155 8
= 9154 1
+ 8928 9141
+ 1 9158
+ 424 9143
+ 5 9160
= 9161 8
+ 424 8
+ 5 8999
= 9163 9164
spec 9006 1 9007
spec 9165 8938 9166
refl 9159
law 9168
subst 9162 9158 8940 9167 9169
+ 9136 1
= 9171 9164
spec 22 8928 5459
spec 9172 9141 9173
subst 9157 9159 8941 9170 9174
refl 9153
law 9176
subst 9156 9152 8941 9175 9177
+ 9137 1
+ 5 9171
= 9179 9180
spec 22 9132 5459
spec 9181 9141 9182
subst 9151 9153 8942 9178 9183
refl 9147
law 9185
subst 9150 9146 8942 9184 9186
+ 9138 1
+ 51 9179
= 9188 9189
spec 7561 9133 7562
spec 9190 9141 9191
subst 9145 9147 8943 9187 9192
* 51 9134
* 1 9134
+ 9194 9195
* 51 9138
* 5 9138
+ 9197 9198
= 9199 1
+ 9134 9195
+ 9138 9198
= 9202 9188
= 9198 1
* 1 9133
+ 52 9205
* 5 9137
+ 5510 9207
= 9208 1
+ 1 9205
+ 5 9207
= 9211 8
= 9207 1
* 1 9132
+ 8928 9214
* 5 9136
+ 424 9216
= 9217 8999
* 5 8
+ 424 59
= 9219 9220
spec 73 1 5564
spec 9221 8928 9222
refl 9215
law 9224
subst 9218 9214 8937 9223 9225
spec 9221 9132 9222
subst 9213 9215 8938 9226 9227
refl 9210
law 9229
subst 9212 9205 8938 9228 9230
+ 1 9207
= 9208 9232
refl 9206
law 9234
subst 9233 52 1 5572 9235
subst 9209 9210 9141 9231 9236
spec 5579 9133 5580
subst 9204 9206 9141 9237 9238
refl 9201
law 9240
subst 9203 9195 9141 9239 9241
+ 1 9198
= 9199 9243
= 9197 1
* 51 9133
+ 7686 9246
* 51 9137
+ 7686 9248
= 9249 1
+ 51 9246
+ 51 9248
= 9252 216
= 9248 1
* 51 9132
+ 55 9255
* 51 9136
+ 217 9257
= 9258 1
+ 1 9255
+ 5 9257
= 9261 8
= 9257 1
* 51 8928
+ 55 9264
* 51 424
+ 217 9266
= 9267 1
+ 1 9264
+ 5 9266
= 9270 8
spec 56 8928 946
refl 9269
law 9273
subst 9271 9264 8928 9272 9274
+ 1 9266
= 9267 9276
refl 9265
law 9278
subst 9277 55 1 6082 9279
subst 9268 9269 9132 9275 9280
spec 6982 1 6983
spec 6981 8928 9282
subst 9263 9265 9132 9281 9283
refl 9260
law 9285
subst 9262 9255 9132 9284 9286
+ 1 9257
= 9258 9288
refl 9256
law 9290
subst 9289 55 1 6082 9291
subst 9259 9260 9133 9287 9292
spec 6981 9132 9282
subst 9254 9256 9133 9293 9294
refl 9251
law 9296
subst 9253 9246 9133 9295 9297
+ 1 9248
= 9249 9299
refl 9247
law 9301
subst 9300 7686 51 7701 9302
subst 9250 9251 9134 9298 9303
spec 7708 9133 7709
subst 9245 9247 9134 9304 9305
refl 9196
law 9307
subst 9244 9194 9134 9306 9308
subst 9200 9201 9142 9242 9309
spec 5682 1 5683
spec 5681 9134 9311
subst 9140 9196 9142 9310 9312
subst 9140 9142 8943 9193 9313
* 216 8945
* 5678 8948
= 9316 5679
= 8948 1
* 216 216
* 5678 5678
= 9320 1
+ 216 9132
spec 7560 9132 8154
* 1 216
+ 7706 9324
* 51 5678
* 5 5678
+ 9326 9327
= 9328 1
+ 216 9324
+ 5678 9327
= 9331 7559
= 9327 1
+ 52 8928
+ 5510 424
+ 1 424
= 9335 9336
refl 9334
law 9338
subst 9337 52 1 5572 9339
spec 5579 1 5580
subst 9333 9334 9132 9340 9341
refl 9330
law 9343
subst 9332 9324 9132 9342 9344
+ 1 9327
= 9328 9346
= 9326 1
+ 7686 217
= 9349 1
+ 51 55
+ 51 217
= 9352 216
refl 9351
law 9354
subst 9353 55 1 6082 9355
+ 1 217
= 9349 9357
refl 7707
law 9359
subst 9358 7686 51 7701 9360
subst 9350 9351 216 9356 9361
spec 7708 1 7709
subst 9348 7707 216 9362 9363
refl 9325
law 9365
subst 9347 7706 216 9364 9366
subst 9329 9330 9322 9345 9367
spec 5681 216 9311
subst 9321 9325 9322 9368 9369
subst 9321 9322 9134 9323 9370
* 216 193
* 5678 6
= 9373 5679
refl 9372
law 9375
subst 9374 193 216 8177 9376
* 1 6
= 8948 9378
refl 8945
law 9380
subst 9379 193 216 8177 9381
subst 9318 9372 9319 9377 9382
subst 9318 9319 9134 9371 9383
refl 9315
law 9385
subst 9317 8945 9134 9384 9386
* 1 8948
= 8949 9388
refl 8946
law 9390
subst 9389 193 216 8177 9391
subst 9131 9315 9135 9387 9392
subst 9131 9135 8943 9314 9393
refl 8947
law 9395
subst 9130 8946 8943 9394 9396
subst 8952 9112 8953 9129 9397
subst 8952 8953 8944 9111 9398
subst 8951 8947 8944 9399 9396
+ 51 216
+ 51 9132
* 9401 9402
+ 51 5678
+ 51 9136
* 9404 9405
= 9406 1
+ 1 9141
+ 51 9408
+ 9402 9409
+ 5 9143
+ 51 9411
+ 9405 9412
= 9413 1
+ 9132 9409
+ 51 9415
+ 9136 9412
+ 51 9417
= 9418 216
= 9417 1
+ 8928 9409
+ 1 9421
+ 424 9412
+ 5 9423
= 9424 8
= 9423 1
+ 8928 9408
+ 51 9427
+ 424 9411
+ 51 9429
= 9430 216
= 9429 1
spec 9165 9141 9166
subst 9432 9159 8941 9170 9433
refl 9428
law 9435
subst 9431 9427 8941 9434 9436
spec 9001 9408 9008
subst 9426 9428 8969 9437 9438
refl 9422
law 9440
subst 9425 9421 8969 9439 9441
spec 9172 9409 9173
subst 9420 9422 8970 9442 9443
subst 9420 8970 8943 8971 9444
refl 9416
law 9446
subst 9419 9415 8943 9445 9447
+ 9405 1
+ 51 9171
= 9449 9450
spec 7561 9132 7562
spec 9451 9409 9452
subst 9414 9416 8944 9448 9453
* 51 9402
* 216 9402
+ 9455 9456
* 51 9405
* 5678 9405
+ 9458 9459
= 9460 1
+ 9402 9456
+ 9405 9459
= 9463 9449
= 9459 1
+ 1 8937
+ 9402 9466
+ 5 8954
+ 9405 9468
= 9469 1
+ 9132 9466
+ 51 9471
+ 9136 9468
+ 51 9473
= 9474 216
= 9473 1
+ 8928 9466
+ 1 9477
+ 424 9468
+ 5 9479
= 9480 8
spec 9165 8937 9166
refl 9478
law 9483
subst 9481 9477 9141 9482 9484
spec 9172 9466 9173
subst 9476 9478 9408 9485 9486
refl 9472
law 9488
subst 9475 9471 9408 9487 9489
spec 9451 9466 9452
subst 9470 9472 9409 9490 9491
* 1 9402
+ 9455 9493
* 5 9405
+ 9458 9495
= 9496 1
+ 9402 9493
+ 9405 9495
= 9499 9449
= 9495 1
+ 52 9214
+ 5510 9216
= 9503 1
+ 1 9214
+ 5 9216
= 9506 8
refl 9505
law 9508
subst 9507 9214 8937 9223 9509
+ 1 9216
= 9503 9511
refl 9502
law 9513
subst 9512 52 1 5572 9514
subst 9504 9505 9466 9510 9515
spec 5579 9132 5580
subst 9501 9502 9466 9516 9517
refl 9498
law 9519
subst 9500 9493 9466 9518 9520
+ 1 9495
= 9496 9522
= 9458 1
+ 7686 9255
+ 7686 9257
= 9526 1
+ 51 9255
+ 51 9257
= 9529 216
refl 9528
law 9531
subst 9530 9255 9132 9284 9532
= 9526 9288
refl 9525
law 9535
subst 9534 7686 51 7701 9536
subst 9527 9528 9402 9533 9537
spec 7708 9132 7709
subst 9524 9525 9402 9538 9539
refl 9494
law 9541
subst 9523 9455 9402 9540 9542
subst 9497 9498 9467 9521 9543
spec 5681 9402 9311
subst 9465 9494 9467 9544 9545
subst 9465 9467 9409 9492 9546
refl 9462
law 9548
subst 9464 9456 9409 9547 9549
+ 1 9459
= 9460 9551
refl 9457
law 9553
subst 9552 9455 9402 9540 9554
subst 9461 9462 9410 9550 9555
* 9404 1
+ 55 5679
= 9557 9558
spec 5682 216 5683
spec 9559 9402 9560
subst 9407 9457 9410 9556 9561
subst 9407 9410 8944 9454 9562
* 193 1
s 9564
* 9401 9565
* 9404 8934
= 9567 9557
= 8934 1
+ 9132 51
+ 9136 51
= 9571 1
+ 51 8928
+ 1 9573
spec 7014 8928 7016
+ 8928 51
+ 1 9576
+ 424 51
+ 5 9578
= 9579 8
= 8999 9336
spec 15 8928 946
spec 9581 51 9582
refl 9577
law 9584
subst 9580 9576 9573 9583 9585
spec 9172 51 9173
subst 9572 9577 9574 9586 9587
subst 9572 9574 9402 9575 9588
s 9132
= 1 9571
+ 9132 0
s 9592
+ 9136 0
s 9594
= 9595 193
add0 9132
law 9597
refl 9593
law 9599
subst 9596 9592 9132 9598 9600
addS 9132 0
law 9602
subst 9572 9593 9590 9601 9603
refl 9570
law 9605
subst 9591 9570 9590 9604 9606
= 8934 193
= 8933 1
* 216 1
* 5678 5
= 9611 1
+ 55 8928
+ 217 424
= 9614 9336
refl 9613
law 9616
subst 9615 55 1 6082 9617
spec 5681 1 9311
subst 9612 9613 9132 9618 9619
= 8933 64
refl 9564
law 9622
subst 9621 193 216 8177 9623
subst 9609 9610 9132 9620 9624
refl 9565
law 9626
subst 9608 9564 9132 9625 9627
subst 9569 9590 9570 9607 9628
subst 9569 9570 9402 9589 9629
refl 9566
law 9631
subst 9568 9565 9402 9630 9632
* 1 8934
= 8935 9634
s 193
= 264 1
+ 216 51
+ 5678 51
= 9639 1
+ 51 8158
+ 51 8126
= 9642 216
refl 9641
law 9644
subst 9643 8158 216 8160 9645
spec 7560 51 8154
subst 9640 9641 9401 9646 9647
s 216
= 1 9639
+ 216 0
s 9651
+ 5678 0
s 9653
= 9654 193
add0 216
law 9656
refl 9652
law 9658
subst 9655 9651 216 9657 9659
addS 216 0
law 9661
subst 9640 9652 9649 9660 9662
refl 9638
law 9664
subst 9650 9638 9649 9663 9665
= 264 193
refl 9636
law 9668
subst 9667 193 216 8177 9669
subst 9637 9649 9638 9666 9670
subst 9637 9638 9401 9648 9671
* 9636 9565
refl 9673
law 9674
subst 9635 9636 9401 9672 9675
subst 8936 9566 9403 9633 9676
subst 8936 9403 8944 9563 9677
subst 8936 8944 8947 9400 9678
subst 8931 193 5 8932 9679
mp 8924 8925 9680
intro 9681
mp 8921 946 9682
intro 9683
gen 9684
mp 196 8914 9685
intro 9686
dne 9687
intro 9688
gen 9689
mp 432 8912 9690
intro 9691
spec 198 1 946
= 0 1
imp 9694 89
imp 329 9695
spec 189 0 946
spec 9696 1 9697
mp 329 9698 946
subst 4264 1 0 946 4387
mp 9694 9699 9700
intro 9701
mp 192 9693 9702
intro 9703
gen 9704
mp 423 9692 9705
intro 9706
imp 410 89
all 9708
= 4049 17
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 696 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
* 193 5
spec 400 9720 946
spec 9719 17 9721
imp 704 89
all 9723
imp 9724 89
spec 9723 1 946
imp 4056 704
* 466 1
+ 9728 5
= 9729 251
imp 9730 89
all 9731
imp 9732 89
imp 9733 89
imp 1282 9734
imp 9735 89
imp 9736 1291
all 9737
= 403 599
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 241 9743
imp 9744 89
= 599 243
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 241 9750
imp 9751 89
imp 9745 9752
all 9753
all 9754
spec 414 112 946
spec 9755 17 9756
spec 9738 5 9757
spec 9727 1 9758
mp 410 9759 946
mp 250 9726 9760
intro 9761
mp 9725 946 9762
intro 9763
gen 9764
mp 9709 9722 9765
intro 9766
dne 9767
gen 9768
gen 9769
gen 9770
mp 421 9707 9771
intro 9772
mp 409 946 4195
intro 9774
dne 9775
mp 241 946 9776
mp 407 946 946
intro 9778
intro 9779
mp 409 946 9780
intro 9781
dne 9782
spec 545 1 946
= 449 1
= 1 4208
subst 9786 403 127 946 4219
subst 9785 403 243 4220 9787
mp 244 9784 9788
intro 9789
mp 547 946 9790
intro 9791
gen 9792
mp 406 9783 9793
intro 9794
dne 9795
mp 247 9777 9796
intro 9797
intro 9798
gen 9799
gen 9800
gen 9801
gen 9802
mp 415 9773 9803
intro 9804
= 389 168
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 387 9810
imp 9811 89
imp 9812 89
all 9813
imp 9814 89
imp 399 9815
all 9816
= 7 168
imp 9818 89
all 9819
imp 9820 89
+ 8915 5
= 9822 0
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
ind 399
+ 58 0
= 9834 0
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 320 9839
imp 9840 89
spec 9830 0 946
mp 320 946 8091
* 193 0
+ 9844 0
= 9845 0
spec 9836 0 946
* 6 0
+ 9848 0
= 9849 1
mul0 193
law 9851
add0 9844
law 9853
subst 9850 9844 0 9852 9854
mp 9846 9847 9855
intro 9856
mp 9838 9843 9857
intro 9858
mp 9841 9842 9859
intro 9860
mp 9832 9833 9861
+ 651 5
= 9863 383
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 7183 9868
imp 9869 89
imp 9870 89
all 9871
imp 9872 89
mp 393 946 946
intro 9874
intro 9875
mp 395 946 9876
intro 9877
dne 9878
+ 4260 5
= 9880 641
imp 9881 89
all 9882
imp 9883 89
imp 9884 89
imp 7270 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
= 6 383
imp 9891 89
= 1616 641
imp 9893 89
all 9894
imp 9895 89
+ 651 168
= 9897 383
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9896 9902
imp 9903 89
spec 9888 6 946
imp 8125 89
= 911 5
imp 9907 89
all 9908
imp 9909 89
imp 9906 9910
imp 1665 9911
spec 210 6 946
spec 9912 383 9913
mp 3365 9914 946
mp 9892 9915 946
mp 9896 946 9916
+ 388 6
= 9918 168
spec 9899 1 946
+ 648 168
= 9921 1
s 389
s 4242
= 9924 193
refl 9923
law 9926
subst 9925 389 17 946 9927
addS 388 5
law 9929
subst 9922 9923 168 9928 9930
mp 9919 9920 9931
intro 9932
mp 9901 9917 9933
intro 9934
mp 9904 9905 9935
intro 9936
mp 9890 946 9937
intro 9938
+ 651 0
= 9940 383
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 5024 9945
imp 9946 89
spec 9888 0 946
spec 320 112 946
mp 5024 946 9949
* 383 193
+ 9951 0
= 9952 168
spec 9942 193 946
+ 4692 0
= 9955 1
+ 388 383
= 4533 1
+ 64 1
+ 64 168
= 9959 9960
= 1 641
= 1 168
refl 6
law 9964
subst 9963 6 383 946 9965
refl 383
law 9967
subst 9962 383 6 9966 9968
+ 58 6
refl 9970
law 9971
subst 9961 6 383 9969 9972
subst 9958 9918 168 9931 9973
mulS 383 1
law 9975
add0 9951
law 9977
subst 9956 9951 9957 9976 9978
subst 9956 9957 168 9974 9979
mp 9953 9954 9980
intro 9981
mp 9944 9950 9982
intro 9983
mp 9947 9948 9984
intro 9985
mp 9890 946 9986
intro 9987
mp 9892 9939 9988
intro 9989
dne 9990
mp 9890 946 9991
intro 9992
gen 9993
mp 392 9879 9994
intro 9995
dne 9996
intro 9997
mp 395 946 4422
intro 9999
dne 10000
mp 387 9998 10001
mp 9873 946 10002
intro 10003
gen 10004
mp 398 946 10005
intro 10006
dne 10007
intro 10008
gen 10009
mp 9817 9862 10010
gen 10011
mp 401 9805 10012
intro 10013
= 8 383
imp 10015 89
all 10016
imp 10017 89
imp 10018 368
imp 329 10019
all 10020
imp 10021 372
imp 10022 89
imp 10023 89
imp 329 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 380 10029
all 10030
= 8 0
imp 10032 89
all 10033
imp 10034 89
imp 10035 368
imp 329 10036
all 10037
imp 10038 200
imp 10039 89
imp 10040 89
imp 329 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
ind 380
= 59 168
imp 10048 89
all 10049
imp 10050 89
imp 10035 10051
imp 329 10052
all 10053
imp 102 89
imp 10054 10055
imp 10056 89
imp 10057 89
imp 320 10058
imp 10059 89
spec 10044 193 946
= 216 0
imp 10062 89
all 10063
imp 10064 89
spec 181 0 946
imp 108 329
imp 325 10067
all 10068
spec 125 51 946
spec 10069 1 10070
spec 10068 0 10071
mp 329 10072 946
mp 10035 10073 946
mp 10065 10066 10074
intro 10075
dne 10076
intro 10077
intro 10078
gen 10079
mp 10054 946 10080
mp 102 10081 4031
intro 10082
mp 10057 9843 10083
intro 10084
mp 10060 10061 10085
intro 10086
mp 10046 10047 10087
= 8 641
imp 10089 89
all 10090
imp 10091 89
imp 10092 368
imp 329 10093
all 10094
imp 715 89
imp 10095 10096
imp 10097 89
imp 10098 89
imp 329 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
* 5 168
= 216 10105
imp 10106 89
all 10107
imp 10108 89
* 17 383
= 59 10110
imp 10111 89
all 10112
imp 10113 89
imp 10018 10114
imp 329 10115
all 10116
= 113 10105
imp 10118 89
all 10119
imp 10120 89
imp 10121 89
imp 10117 10122
imp 10123 89
imp 10124 89
imp 10109 10125
imp 10126 89
spec 10102 9378 946
= 216 168
imp 10129 89
all 10130
imp 10131 89
spec 336 1 946
spec 335 6 10133
mp 329 10134 946
spec 320 5 946
mp 10132 10135 10136
mp 10109 946 10137
imp 9963 89
= 70 112
imp 10140 89
all 10141
imp 10142 89
= 70 148
imp 10144 89
all 10145
imp 10146 89
imp 10143 10147
spec 349 1 946
spec 348 5 10149
spec 10148 168 10150
imp 448 259
imp 329 10152
spec 10153 1 946
mp 329 10154 946
spec 351 17 7393
spec 209 168 4798
mp 10018 10157 946
mp 10139 10158 946
mp 387 10156 10159
mp 364 10155 10160
mp 368 10151 10161
mp 10114 946 10162
intro 10163
= 64 10105
spec 10112 5 946
= 7514 10110
subst 4264 1 168 946 4387
* 1 383
= 388 10169
spec 66 168 946
spec 10170 5 10171
subst 10167 168 1 10168 10172
mp 10165 10166 10173
intro 10174
mp 10114 946 10175
intro 10176
mp 10139 10164 10177
intro 10178
dne 10179
intro 10180
intro 10181
gen 10182
mp 10117 946 10183
= 8 10105
imp 10185 89
all 10186
imp 10187 89
spec 3140 1 3141
spec 4965 9378 10189
mp 121 10190 946
spec 359 1 946
spec 358 6 10192
mp 10132 10193 10136
mp 10188 10191 10194
mp 10121 10184 10195
intro 10196
mp 10124 10138 10197
intro 10198
mp 10127 10128 10199
intro 10200
intro 10201
mp 121 946 946
intro 10203
intro 10204
mp 373 946 10205
intro 10206
dne 10207
mp 121 10202 10208
intro 10209
mp 371 946 946
intro 10211
intro 10212
mp 373 946 10213
intro 10214
dne 10215
mp 371 10210 10216
intro 10217
mp 374 946 946
intro 10219
intro 10220
mp 376 946 10221
intro 10222
dne 10223
mp 374 10218 10224
intro 10225
mp 376 946 3322
intro 10227
dne 10228
mp 329 10226 10229
intro 10230
mp 377 10231 946
mp 10104 946 10232
intro 10233
gen 10234
mp 379 946 10235
intro 10236
dne 10237
intro 10238
gen 10239
mp 10031 10088 10240
gen 10241
mp 382 10014 10242
intro 10243
+ 5513 1
= 10245 69
imp 10246 89
all 10247
imp 10248 89
= 25 5513
imp 10250 89
all 10251
imp 10252 89
= 113 6366
imp 10254 89
all 10255
imp 10256 89
+ 6366 1
= 10258 5
imp 10259 89
all 10260
imp 10261 89
imp 10262 121
imp 10257 10263
spec 4966 5510 4967
spec 10264 59 10265
= 5 5510
spec 4805 5510 4806
= 1 5513
refl 5510
law 10270
subst 10269 5510 5 5536 10271
mp 10267 10268 10272
mp 10253 10266 10273
= 10258 148
imp 10275 89
all 10276
imp 10277 89
imp 329 10278
imp 7205 10279
= 147 6377
imp 10281 89
all 10282
imp 10283 89
imp 108 10284
imp 5016 10285
all 10286
= 2856 112
imp 10288 89
all 10289
imp 10290 89
* 449 17
+ 10292 1
= 10293 148
imp 10294 89
all 10295
imp 10296 89
imp 108 10297
imp 10291 10298
all 10299
all 10300
spec 157 5 946
spec 10301 5 10302
spec 10287 51 10303
spec 10280 1 10304
mp 3357 10305 3359
mp 329 10306 946
mp 10249 10274 10307
intro 10308
gen 10309
gen 10310
mp 360 10244 10311
intro 10312
+ 8128 1
= 10314 8126
imp 10315 89
all 10316
imp 10317 89
= 6244 18
imp 10319 89
all 10320
imp 10321 89
imp 10322 4963
all 10323
spec 166 5 946
spec 10324 1 10325
spec 164 51 10326
= 169 8126
imp 10328 89
all 10329
imp 10330 89
= 10314 168
imp 10332 89
all 10333
imp 10334 89
+ 6529 1
= 10336 383
imp 10337 89
all 10338
imp 10339 89
= 10336 5
imp 10341 89
all 10342
imp 10343 89
imp 1665 10344
imp 10340 10345
+ 5691 1
= 10347 17
imp 10348 89
all 10349
imp 10350 89
= 10347 5
imp 10352 89
all 10353
imp 10354 89
imp 108 10355
imp 10351 10356
all 10357
spec 125 8126 946
spec 10358 6 10359
spec 10346 8158 10360
= 8126 6
imp 8130 10344
spec 110 8126 946
spec 10363 6 10364
subst 9963 6 5678 8147 9965
subst 8130 5678 6 10366 8127
mp 10362 10365 10367
mp 10335 10361 10368
= 7 8126
imp 10370 89
all 10371
imp 10372 89
= 745 168
imp 10374 89
all 10375
imp 10376 89
imp 186 1665
imp 10377 10378
spec 3420 193 3421
spec 10379 8158 10380
mp 173 10381 946
= 193 8158
imp 8157 186
spec 110 193 946
spec 10384 8158 10385
subst 8161 8158 216 8160 8175
subst 8157 216 8158 10387 8177
mp 10383 10386 10388
mp 10373 10382 10389
mp 10331 10369 10390
mp 10318 10327 10391
intro 10392
gen 10393
gen 10394
mp 353 10313 10395
intro 10396
= 6023 433
imp 10398 89
all 10399
imp 10400 89
* 112 64
= 10402 69
spec 10399 64 946
* 127 6176
= 10405 1
* 338 5
* 6377 17
= 10408 7514
refl 10407
law 10410
subst 10409 338 17 946 10411
= 1 10408
spec 6886 1 6887
spec 6412 5 10414
subst 10413 10407 10402 10415 10411
subst 10406 10407 69 10412 10416
mp 10403 10404 10417
intro 10418
mp 10401 946 10419
intro 10420
gen 10421
mp 341 946 10422
intro 10423
dne 10424
intro 10425
gen 10426
gen 10427
gen 10428
mp 350 10397 10429
intro 10430
+ 7686 1
= 10432 69
imp 10433 89
all 10434
imp 10435 89
= 216 7686
imp 10437 89
all 10438
imp 10439 89
= 10432 5
imp 10441 89
all 10442
imp 10443 89
imp 10444 329
imp 10440 10445
spec 10069 7686 10070
spec 10446 59 10447
= 51 7686
= 51 1
imp 10450 329
spec 110 51 946
spec 10451 7686 10452
= 1 7686
refl 7686
law 10455
subst 10454 7686 51 7701 10456
mp 10449 10453 10457
mp 10440 10448 10458
= 10432 148
imp 10460 89
all 10461
imp 10462 89
imp 329 10463
imp 574 10464
= 5035 6377
imp 10466 89
all 10467
imp 10468 89
imp 108 10469
imp 444 10470
all 10471
spec 5050 5 5051
spec 10472 51 10473
spec 10465 1 10474
mp 325 10475 946
mp 329 10476 946
mp 10436 10459 10477
intro 10478
intro 10479
gen 10480
gen 10481
mp 337 10431 10482
intro 10483
imp 97 320
spec 175 0 946
spec 10485 1 10486
mp 97 10487 7165
gen 10488
mp 321 10484 10489
intro 10490
= 0 224
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 222 10496
imp 10497 89
imp 453 261
all 10499
= 0 274
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 272 10505
imp 10506 89
imp 10500 10507
imp 10500 89
= 0 288
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
imp 287 10514
imp 10515 89
imp 10509 10516
imp 10517 89
imp 10508 10518
imp 10519 89
imp 3393 10520
imp 235 10521
all 10522
all 10523
imp 10498 89
imp 10524 10525
imp 10526 89
imp 10527 89
imp 10498 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
spec 313 0 946
* 51 0
s 10535
= 216 10536
imp 10537 89
all 10538
imp 10539 89
* 1 10536
+ 10541 0
= 0 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10540 10547
imp 10548 89
* 168 0
s 10550
= 7 10551
imp 10552 89
all 10553
imp 10554 89
* 1 10551
+ 10556 5
= 0 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10555 10562
imp 10563 89
* 266 0
s 10565
= 265 10566
imp 10567 89
all 10568
imp 10569 89
* 1 10566
+ 10571 6
= 0 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10570 10577
imp 10578 89
imp 867 10579
= 7 10566
imp 10581 89
all 10582
imp 10583 89
+ 10571 5
= 0 10585
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 10584 10590
imp 10591 89
imp 868 10592
imp 10593 89
imp 10580 10594
imp 10595 89
imp 10564 10596
imp 235 10597
all 10598
all 10599
imp 10549 89
imp 10600 10601
imp 10602 89
imp 10603 89
imp 10549 10604
imp 10605 89
spec 10531 0 946
+ 51 0
= 10608 10536
spec 10538 0 946
= 10608 1
= 1 10536
= 10536 193
mul0 51
law 10614
refl 10536
law 10616
subst 10613 10535 0 10615 10617
subst 10612 10536 51 10618 10617
add0 51
law 10620
subst 10611 51 10536 10619 10621
mp 10609 10610 10622
intro 10623
mp 10540 946 10624
* 0 10536
+ 10626 0
= 0 10627
spec 10544 0 946
= 1 10627
= 10627 1
+ 0 0
add0 0
law 10633
= 10627 8163
= 10626 1
* 0 51
spec 49 51 946
= 10626 48
refl 10626
law 10640
subst 10639 10536 51 10618 10641
subst 10636 10637 0 10638 10642
refl 10627
law 10644
subst 10635 10626 0 10643 10645
subst 10631 10632 0 10634 10646
subst 10630 10627 0 10647 10645
mp 10628 10629 10648
intro 10649
mp 10546 10625 10650
intro 10651
mp 10549 946 10652
mp 10600 946 3433
mp 10549 10654 10652
intro 10655
mp 10603 10653 10656
intro 10657
mp 10606 10607 10658
intro 10659
mp 10533 10534 10660
intro 10661
gen 10662
mp 316 10491 10663
intro 10664
spec 3420 1 3421
spec 7159 5 10666
spec 1977 1 1978
mp 108 10668 946
mp 187 10669 946
mp 186 10667 10670
mp 204 10671 946
mp 3402 3403 10672
intro 10673
dne 10674
intro 10675
intro 10676
gen 10677
gen 10678
mp 215 10665 10679
intro 10680
mp 192 9693 946
= 642 112
imp 10683 89
all 10684
imp 10685 89
spec 10684 1 946
+ 641 5
= 10688 1
= 1 133
refl 135
law 10691
subst 10690 135 17 946 10692
subst 5327 17 135 10693 5334
= 10688 128
+ 51 3147
+ 112 193
+ 127 6
= 1 10698
= 10698 1
+ 112 216
+ 127 5678
= 10702 1
+ 51 113
+ 51 2946
= 10705 216
spec 5916 1 5917
refl 10704
law 10708
subst 10706 113 3147 10707 10709
+ 127 216
+ 51 128
= 10711 10712
spec 5928 51 5929
spec 10713 1 10714
subst 10703 10704 10696 10710 10715
= 10698 128
refl 10697
law 10718
subst 10717 193 216 8177 10719
subst 10700 10701 10696 10716 10720
subst 10699 10697 10696 10721 10719
+ 6321 1
+ 5659 5
= 10724 1
+ 5659 1
= 10726 10712
spec 7561 112 7562
spec 10727 1 10728
subst 10725 10704 10696 10710 10729
= 10688 13
refl 745
law 10732
subst 10731 383 6321 6547 10733
subst 10689 10723 10696 10730 10734
subst 10689 10696 10697 10722 10735
subst 10695 193 5 8932 10736
subst 10689 135 17 10694 10737
mp 7154 10687 10738
intro 10739
mp 10686 946 10740
intro 10741
gen 10742
mp 196 10682 10743
intro 10744
dne 10745
mp 7157 946 10746
intro 10747
= 112 1
= 112 113
= 1 6533
refl 8133
law 10752
subst 10751 8133 17 8549 10753
subst 10750 0 1 9700 10754
subst 10749 25 5 946 10755
mp 37 946 10756
intro 10757
dne 10758
mp 7157 946 10759
intro 10760
mp 192 10748 10761
intro 10762
dne 10763
mp 7157 946 10764
intro 10765
gen 10766
mp 107 946 10767
intro 10768
dne 10769
intro 10770
intro 10771
gen 10772
gen 10773
mp 211 10681 10774
intro 10775
imp 186 89
= 8 168
imp 10778 89
all 10779
imp 10780 89
imp 10777 10781
all 10782
imp 206 10783
all 10784
imp 97 89
imp 10786 10035
all 10787
ind 206
mp 97 946 7165
intro 10790
dne 10791
intro 10792
gen 10793
mp 10788 10789 10794
= 25 383
imp 10796 89
all 10797
imp 10798 89
spec 175 1 946
spec 174 17 10800
imp 10096 448
spec 10802 1 946
= 642 6
imp 10804 89
all 10805
imp 10806 89
imp 715 10807
spec 175 17 946
spec 10808 1 10809
mp 121 10810 946
subst 3417 193 5 8932 10811
mp 7157 946 10812
intro 10813
mp 372 10803 10814
mp 364 10801 10815
subst 10092 193 5 8932 10816
mp 10799 946 10817
intro 10818
gen 10819
mp 196 10682 10820
intro 10821
dne 10822
mp 10781 946 10823
intro 10824
spec 97 6 946
subst 10018 0 1 9700 10826
mp 10781 946 10827
intro 10828
mp 192 10825 10829
intro 10830
dne 10831
intro 10832
gen 10833
intro 10834
gen 10835
mp 10785 10795 10836
mp 207 10776 10837
intro 10838
= 193 0
imp 10840 89
= 6 193
imp 10842 89
all 10843
imp 10844 89
imp 10841 10845
imp 198 10846
all 10847
= 0 0
imp 10849 89
= 0 193
imp 10851 89
all 10852
imp 10853 89
imp 10850 10854
ind 198
refl 0
law 10857
mp 10849 946 10858
intro 10859
dne 10860
intro 10861
mp 10855 10856 10862
= 193 193
spec 10843 1 946
refl 193
law 10866
mp 10864 10865 10867
intro 10868
intro 10869
intro 10870
gen 10871
mp 10848 10863 10872
mp 199 10839 10873
intro 10874
mp 186 10667 946
spec 110 1 946
spec 109 5 10877
subst 2029 5 1 946 2031
mp 4264 10878 10879
mp 204 10876 10880
mp 3402 3403 10881
intro 10882
intro 10883
gen 10884
gen 10885
mp 190 10875 10886
intro 10887
nz 1
law 10889
+ 5 193
= 10891 8131
+ 1 6
= 10893 8163
= 6 0
imp 10894 10895
+ 1 168
= 10897 13
= 168 5
imp 10898 10899
all 10900
spec 46 193 946
spec 10901 0 10902
spec 10896 5 10903
+ 17 6
= 10905 1
= 1 8133
refl 8131
law 10908
subst 10907 8131 5 8137 10909
subst 8109 5 8131 10910 946
+ 17 5678
= 10912 1
+ 17 216
= 10914 8119
spec 5769 51 5770
spec 10915 1 10916
subst 10913 7013 8106 8117 10917
= 10905 25
refl 10891
law 10920
subst 10919 193 216 8177 10921
subst 10906 7012 8106 10918 10922
subst 10906 8106 7 8152 10923
subst 10906 7 8131 10911 10924
mp 10892 10904 10925
mp 10840 10890 10926
mp 89 946 10927
intro 10928
gen 10929
mp 179 946 10930
intro 10931
dne 10932
intro 10933
gen 10934
mp 182 10888 10935
intro 10936
spec 10375 1 946
+ 383 5
= 10939 193
= 1 135
refl 25
law 10942
subst 10941 25 5 946 10943
subst 2029 5 25 10944 2031
= 10939 1
+ 51 42
s 25
s 135
= 1 10949
= 10949 1
+ 42 51
+ 5 112
+ 10953 51
= 10954 1
+ 1 8110
spec 7014 17 7016
+ 1 8128
+ 5 6529
= 10959 8
refl 10958
law 10961
subst 10960 8128 8110 8544 10962
+ 10953 1
= 10964 5767
spec 22 17 5459
spec 10965 51 10966
subst 10955 10958 10956 10963 10967
subst 10955 10956 10947 10957 10968
s 42
= 1 10954
+ 42 0
s 10972
+ 10953 0
s 10974
= 10975 193
add0 42
law 10977
refl 10973
law 10979
subst 10976 10972 42 10978 10980
addS 42 0
law 10982
subst 10955 10973 10970 10981 10983
refl 10952
law 10985
subst 10971 10952 10970 10984 10986
= 10949 193
spec 3148 1 3149
refl 10948
law 10990
subst 10988 25 42 10989 10991
subst 10951 10970 10952 10987 10992
subst 10951 10952 10947 10969 10993
subst 10950 10948 10947 10994 10991
+ 6321 5
= 10996 1
+ 51 135
= 10998 216
refl 8119
law 11000
subst 10999 25 42 10989 11001
= 10723 10704
spec 7561 17 7562
spec 11003 1 11004
subst 10997 8119 10947 11002 11005
= 10939 13
refl 169
law 11008
subst 11007 168 8110 8559 11009
subst 10946 8118 10947 11006 11010
subst 10946 10947 10948 10995 11011
subst 10940 25 5 10945 11012
mp 170 10938 11013
intro 11014
mp 10377 946 11015
intro 11016
gen 11017
mp 107 946 11018
intro 11019
dne 11020
intro 11021
gen 11022
gen 11023
mp 176 10937 11024
intro 11025
spec 130 1 946
+ 113 5
= 11028 18
= 6244 113
= 2946 112
imp 11030 11031
= 2795 8
= 2794 5
imp 11033 11034
all 11035
spec 40 113 946
spec 11036 17 11037
spec 11032 5 11038
+ 2946 17
= 11040 1
+ 1 10953
+ 133 5
= 1 11043
= 11043 1
+ 17 127
+ 11046 5
= 11047 1
+ 5 3147
spec 32 112 5785
+ 17 2946
= 11051 25
refl 5767
law 11053
subst 11052 113 3147 10707 11054
+ 11046 1
+ 17 128
= 11056 11057
spec 5416 112 5417
spec 11058 1 11059
subst 11048 5767 11049 11055 11060
subst 11048 11049 11042 11050 11061
= 11043 13
spec 5916 5 5917
refl 159
law 11065
subst 11063 135 10953 11064 11066
subst 11045 10964 11042 11062 11067
subst 11044 159 11042 11068 11066
+ 3147 5
+ 5 127
+ 11071 17
= 11072 1
+ 1 135
+ 5 133
= 11075 8
refl 11074
law 11077
subst 11076 135 10953 11064 11078
+ 11071 1
= 11080 5937
spec 22 112 5459
spec 11081 5 11082
subst 11073 11074 11042 11079 11083
= 11040 42
refl 11028
law 11086
subst 11085 113 3147 10707 11087
subst 11041 11070 11042 11084 11088
subst 11041 11042 159 11069 11089
subst 11041 159 18 946 11090
mp 11029 11039 11091
mp 114 11027 11092
intro 11093
mp 132 946 11094
intro 11095
gen 11096
mp 162 946 11097
intro 11098
dne 11099
intro 11100
gen 11101
gen 11102
gen 11103
mp 167 11026 11104
intro 11105
* 449 112
+ 11107 1
= 11108 146
imp 11109 89
all 11110
imp 11111 89
* 251 127
+ 11113 1
= 11114 11107
imp 11115 89
all 11116
imp 11117 89
+ 6152 6023
+ 11107 11119
= 11120 146
spec 11116 11119 946
+ 6177 64
+ 11113 11123
= 11124 6670
= 1 5296
refl 556
law 11127
subst 11126 556 127 946 11128
subst 4210 127 556 11129 4212
* 5296 5
+ 6177 11131
+ 11113 11132
* 5296 1
= 11133 11134
= 1 2946
refl 113
law 11137
subst 11136 113 17 946 11138
subst 5327 17 113 11139 5334
= 11133 1
+ 6152 6292
+ 5340 11142
+ 64 11143
* 556 113
* 5296 2946
= 1 11146
= 11146 1
+ 5 449
* 11149 3147
+ 17 251
* 11151 11071
= 11152 1
+ 64 6152
+ 5340 6292
+ 11154 11155
+ 6176 6177
* 127 251
+ 5359 11158
+ 11157 11159
= 11160 1
+ 6152 11155
+ 64 11162
+ 6177 11159
+ 6176 11164
= 11165 6195
+ 6177 5386
+ 5359 7546
= 11167 11168
spec 8603 5340 8604
spec 11169 6292 11170
refl 11163
law 11172
subst 11166 11162 11143 11171 11173
+ 11157 1
+ 6176 7546
= 11175 11176
spec 6312 6152 6313
spec 11177 11155 11178
subst 11161 11163 11144 11174 11179
* 5 3147
* 449 3147
+ 11181 11182
* 17 11071
* 251 11071
+ 11184 11185
= 11186 1
+ 11154 11182
+ 11157 11185
= 11189 11175
= 11185 1
+ 5675 11107
+ 5996 11113
= 11193 1
+ 5340 11107
+ 5359 11113
= 11196 5386
spec 6003 112 6004
refl 11195
law 11199
subst 11197 11107 6292 11198 11200
+ 1 11113
= 11193 11202
refl 11192
law 11204
subst 11203 5675 5340 6005 11205
subst 11194 11195 11155 11201 11206
* 251 8
+ 5996 6002
= 11208 11209
* 599 8
* 599 5
+ 11212 8747
= 11211 11213
all 11214
spec 74 449 946
spec 11215 1 11216
spec 11210 112 11217
subst 11191 11192 11155 11207 11218
refl 11188
law 11220
subst 11190 11182 11155 11219 11221
+ 1 11185
= 11186 11223
= 11184 1
+ 59 6152
+ 69 6177
= 11227 8423
refl 11226
law 11229
subst 11228 59 64 7606 11230
spec 5527 1 5528
spec 72 112 11232
subst 11225 11226 11154 11231 11233
refl 11183
law 11235
subst 11224 11181 11154 11234 11236
subst 11187 11188 11156 11222 11237
* 11151 1
+ 70 6002
= 11239 11240
* 135 1
+ 338 59
= 11242 11243
all 11244
spec 80 5 946
spec 11245 449 11246
spec 11241 3147 11247
subst 11153 11183 11156 11238 11248
subst 11153 11156 11144 11180 11249
* 11149 113
* 11151 2946
= 11252 11239
refl 11251
law 11254
subst 11253 113 3147 10707 11255
* 1 2946
= 11146 11257
spec 5621 5 5622
refl 11145
law 11260
subst 11258 556 11149 11259 11261
subst 11148 11251 11150 11256 11262
subst 11148 11150 11144 11250 11263
subst 11147 11145 11144 11264 11261
+ 5340 6152
+ 64 11266
+ 6292 11267
+ 5359 6177
+ 6176 11269
+ 11158 11270
= 11271 1
+ 6292 11266
+ 64 11273
+ 11158 11269
+ 6176 11275
= 11276 6195
= 11275 1
+ 6292 6152
+ 5340 11279
+ 11158 6177
+ 5359 11281
= 11282 5386
+ 11158 1
+ 1 11158
= 11284 11285
spec 15 6292 946
spec 11286 6152 11287
refl 11280
law 11289
subst 11283 11279 11142 11288 11290
+ 11158 5386
+ 5359 11284
= 11292 11293
* 449 599
+ 11295 8
+ 11295 1
+ 5 11297
= 11296 11298
all 11299
spec 34 6292 946
spec 11300 5340 11301
spec 11294 6152 11302
subst 11278 11280 11143 11291 11303
refl 11274
law 11305
subst 11277 11273 11143 11304 11306
+ 11158 6195
+ 6176 11284
= 11308 11309
spec 11300 64 11301
spec 11310 11266 11311
subst 11272 11274 11144 11307 11312
* 556 1
+ 6152 11314
+ 6292 11315
+ 11158 11132
= 11317 11284
= 11132 1
+ 64 5340
+ 6152 11320
+ 6176 5359
+ 6177 11322
= 11323 1
+ 6152 5340
+ 64 11325
+ 6177 5359
+ 6176 11327
= 11328 6195
spec 8424 5340 8425
refl 11326
law 11331
subst 11329 11325 11266 11330 11332
+ 6177 6195
= 11334 11176
spec 8603 64 8604
spec 11335 5340 11336
subst 11324 11326 11267 11333 11337
= 11132 7546
= 11131 1
* 11149 1
* 11151 5
= 11342 1
+ 59 5675
+ 69 5996
= 11345 1
+ 64 5675
+ 6176 5996
= 11348 6195
refl 11347
law 11350
subst 11349 5675 5340 6005 11351
= 11345 6009
refl 11344
law 11354
subst 11353 59 64 7606 11355
subst 11346 11347 11320 11352 11356
spec 11241 1 11247
subst 11343 11344 11320 11357 11358
= 11131 64
refl 11314
law 11361
subst 11360 556 11149 11259 11362
subst 11340 11341 11320 11359 11363
refl 11315
law 11365
subst 11339 11314 11320 11364 11366
subst 11319 11321 11267 11338 11367
refl 11316
law 11369
subst 11318 11315 11267 11368 11370
+ 1 11132
= 11133 11372
+ 11107 11315
refl 11374
law 11375
subst 11373 11107 6292 11198 11376
subst 11141 11316 11268 11371 11377
subst 11141 11268 11144 11313 11378
subst 11141 11144 11145 11265 11379
subst 11135 113 17 11140 11380
subst 11125 556 127 11130 11381
mp 11121 11122 11382
intro 11383
mp 11118 946 11384
intro 11385
gen 11386
mp 116 946 11387
intro 11388
dne 11389
mp 11112 946 11390
intro 11391
gen 11392
mp 131 946 11393
intro 11394
dne 11395
intro 11396
intro 11397
gen 11398
gen 11399
gen 11400
gen 11401
mp 158 11106 11402
intro 11403
+ 449 112
+ 11405 1
= 11406 133
imp 11407 89
all 11408
imp 11409 89
+ 251 127
+ 11411 1
= 11412 11405
imp 11413 89
all 11414
imp 11415 89
+ 11405 8
= 11417 133
spec 11414 8 946
+ 11411 18
= 11420 3147
+ 5296 1
= 11420 11422
= 11420 1
+ 112 449
+ 5 11425
+ 1 11426
+ 556 113
+ 5296 2946
= 1 11429
= 11429 1
+ 11149 3147
+ 11151 11071
= 11433 1
+ 1 11425
+ 5 11435
spec 32 11425 5785
+ 449 3147
+ 5 11438
+ 251 11071
+ 17 11440
= 11441 25
= 11440 1
+ 1 11405
+ 5 11411
= 11445 8
spec 5621 112 5622
refl 11444
law 11448
subst 11446 11405 11425 11447 11449
+ 251 8
+ 5 2868
= 11451 11452
+ 599 8
+ 5 2883
= 11454 11455
all 11456
spec 34 449 946
spec 11457 1 11458
spec 11453 112 11459
subst 11443 11444 11435 11450 11460
refl 11439
law 11462
subst 11442 11438 11435 11461 11463
+ 11151 1
+ 17 2868
= 11465 11466
spec 5416 449 5417
spec 11467 3147 11468
subst 11434 11439 11436 11464 11469
subst 11434 11436 11427 11437 11470
+ 11149 113
+ 11151 2946
= 11473 11465
refl 11472
law 11475
subst 11474 113 3147 10707 11476
+ 1 2946
= 11429 11478
refl 11428
law 11480
subst 11479 556 11149 11259 11481
subst 11431 11472 11432 11477 11482
subst 11431 11432 11427 11471 11483
subst 11430 11428 11427 11484 11481
+ 11425 13
+ 127 251
+ 11487 5468
= 11488 1
+ 1 11149
+ 112 11490
+ 5 11151
+ 127 11492
= 11493 1
+ 112 11149
+ 1 11495
+ 127 11151
+ 5 11497
= 11498 8
+ 127 25
= 11500 11057
spec 5928 5 5929
spec 11501 449 11502
refl 11496
law 11504
subst 11499 11495 11426 11503 11505
spec 5938 11149 5939
subst 11494 11496 11427 11506 11507
+ 449 13
+ 112 11509
+ 251 5468
+ 127 11511
= 11512 128
= 11511 1
+ 1 556
+ 5 5296
= 11516 8
refl 11515
law 11518
subst 11517 556 11149 11259 11519
spec 11453 5 11459
subst 11514 11515 11490 11520 11521
refl 11510
law 11523
subst 11513 11509 11490 11522 11524
+ 11487 1
+ 127 2868
= 11526 11527
+ 556 1
= 11529 5925
all 11530
spec 23 112 946
spec 11531 449 11532
spec 11528 13 11533
subst 11489 11510 11491 11525 11534
subst 11489 11491 11427 11508 11535
+ 11425 8
+ 11487 18
= 11538 11526
refl 11537
law 11540
subst 11539 8 13 5727 11541
+ 1 18
= 11420 11543
refl 11417
law 11545
subst 11544 11405 11425 11447 11546
subst 11424 11537 11486 11542 11547
subst 11424 11486 11427 11536 11548
subst 11424 11427 11428 11485 11549
subst 11423 113 17 11140 11550
subst 11421 556 127 11130 11551
mp 11418 11419 11552
intro 11553
mp 11416 946 11554
intro 11555
gen 11556
mp 116 946 11557
intro 11558
dne 11559
mp 11410 946 11560
intro 11561
gen 11562
mp 131 946 11563
intro 11564
dne 11565
intro 11566
intro 11567
gen 11568
gen 11569
gen 11570
gen 11571
mp 145 11404 11572
intro 11573
= 5936 17
spec 10289 8 946
+ 449 18
= 11577 1
= 11577 13
= 1 2794
subst 11580 2946 112 946 2953
refl 112
law 11582
subst 7348 112 2946 11581 11583
+ 1 11071
+ 2794 5
= 1 11586
= 11586 1
+ 3144 5
= 11589 1
+ 5 4244
spec 32 127 5785
+ 17 556
= 11593 25
spec 5692 1 5693
refl 5937
law 11596
subst 11594 128 4244 11595 11597
+ 3144 1
+ 17 2856
= 11599 11600
spec 5416 127 5417
spec 11601 1 11602
subst 11590 5937 11591 11598 11603
subst 11590 11591 11585 11592 11604
= 11586 13
spec 5692 5 5693
refl 6244
law 11608
subst 11606 2946 11071 11607 11609
subst 11588 11080 11585 11605 11610
subst 11587 6244 11585 11611 11609
+ 127 13
+ 449 5468
= 11614 1
+ 5 2794
= 11616 8
refl 11478
law 11618
subst 11617 2946 11071 11607 11619
all 11453
spec 34 127 946
spec 11621 1 11622
spec 5927 5 11623
subst 11615 11478 11585 11620 11624
= 11577 2856
refl 5936
law 11627
subst 11626 8 13 5727 11628
subst 11578 11613 11585 11625 11629
subst 11578 11585 6244 11612 11630
subst 11579 2946 112 11584 11631
subst 11578 113 17 11140 11632
mp 11575 11576 11633
intro 11634
mp 10291 946 11635
intro 11636
gen 11637
mp 116 946 11638
intro 11639
dne 11640
mp 4963 946 11641
intro 11642
gen 11643
mp 116 946 11644
intro 11645
dne 11646
intro 11647
intro 11648
gen 11649
gen 11650
gen 11651
mp 126 11574 11652
intro 11653
= 8131 1
spec 106 0 946
= 8133 1
subst 11657 5 1 946 8137
mp 11655 11656 11658
intro 11659
intro 11660
gen 11661
gen 11662
mp 111 11654 11663
intro 11664
= 8158 193
spec 100 51 946
= 1 6
subst 11668 193 216 8177 10867
subst 8162 216 193 11669 8160
mp 11666 11667 11670
intro 11671
gen 11672
mp 103 11665 11673
intro 11674
spec 95 1 946
spec 3 1 946
mp 3 11676 11677
intro 11678
gen 11679
mp 98 11675 11680
intro 11681
= 8163 1
spec 90 0 946
mp 11683 11684 8167
intro 11685
gen 11686
mp 93 11682 11687
intro 11688
* 69 193
* 5 193
* 17 11691
= 11690 11692
imp 84 11693
all 11694
* 59 0
* 1 0
* 5 11697
= 11696 11698
ind 84
* 69 0
= 11701 1
* 5 0
* 17 0
= 11704 70
= 1 11703
mul0 1
law 11707
refl 11697
law 11709
subst 11706 11697 0 11708 11710
refl 11703
law 11712
subst 11705 0 11697 11711 11713
= 1 11704
mul0 5
law 11716
subst 11715 11703 0 11717 11713
subst 9694 11703 11698 11714 11718
mul0 59
law 11720
subst 11702 0 11698 11719 11721
mp 11699 11700 11722
* 433 6
= 11724 1
+ 82 69
* 433 5
+ 11727 433
= 11728 1
+ 83 69
+ 8854 433
= 11731 1
+ 59 5
* 17 11733
+ 69 17
* 112 11735
= 11736 338
* 17 6
= 1 11738
mulS 5 1
law 11740
refl 11691
law 11742
subst 11739 11691 11733 11741 11743
refl 11734
law 11745
subst 11737 11733 11691 11744 11746
= 1 11736
+ 69 1
* 112 11749
+ 8854 338
= 11750 11751
spec 6380 59 6381
spec 11752 5 11753
subst 11748 11734 11730 11754 11746
subst 11732 11734 11692 11747 11755
= 11728 7911
refl 11726
law 11758
subst 11757 82 83 946 11759
subst 11729 11730 11692 11756 11760
mulS 69 1
law 11762
subst 11725 11726 11692 11761 11763
intro 11764
gen 11765
mp 11695 11723 11766
gen 11767
gen 11768
mp 87 11689 11769
intro 11770
+ 112 17
* 11772 5
= 11773 1
* 1 18
* 5 11772
= 11776 1
+ 7514 64
+ 6152 6176
= 11779 1
+ 70 64
+ 148 6176
+ 148 1
= 11782 11783
spec 66 1 946
spec 65 5 11785
refl 11781
law 11787
subst 11784 64 59 11786 11788
+ 1 6176
= 11779 11790
spec 65 17 11785
refl 11778
law 11793
subst 11791 7514 70 11792 11794
subst 11780 11781 77 11789 11795
* 5 113
+ 6152 59
= 11797 11798
spec 73 17 5564
spec 11799 5 11800
subst 11777 11778 77 11796 11801
* 11772 1
* 1 11772
= 11803 11804
spec 66 18 946
spec 11805 1 11806
subst 11774 11775 77 11802 11807
gen 11808
gen 11809
gen 11810
mp 81 11771 11811
intro 11812
* 17 10891
* 17 193
+ 69 11815
= 11814 11816
imp 72 11817
all 11818
* 5 8163
+ 59 11703
= 11820 11821
ind 72
* 17 8131
= 11824 1
= 69 1
+ 59 0
+ 69 0
= 11828 11749
refl 11827
law 11830
subst 11829 0 11703 11718 11831
= 1 11828
add0 59
law 11834
subst 11833 11827 59 11835 11831
subst 11826 11827 11821 11832 11836
= 11824 70
refl 11820
law 11839
subst 11838 8163 1 8167 11840
subst 11825 59 11821 11837 11841
mp 11822 11823 11842
* 112 10905
= 11844 1
* 17 9
s 18
* 112 11847
= 11848 1
+ 68 17
* 112 18
+ 11851 112
= 11852 1
+ 71 17
+ 433 148
+ 11855 112
= 11856 1
+ 70 17
+ 69 11858
+ 148 112
+ 433 11860
+ 433 1
= 11861 11862
* 112 6
= 1 11864
mulS 17 1
law 11866
refl 11815
law 11868
subst 11865 11815 11858 11867 11869
refl 11859
law 11871
subst 11863 11858 11815 11870 11872
+ 11855 1
+ 433 11783
= 11874 11875
+ 6147 5
+ 11877 1
+ 6147 8
= 11878 11879
all 11880
spec 23 69 946
spec 11881 70 11882
spec 11876 17 11883
subst 11857 11859 11816 11873 11884
= 11852 3147
refl 11850
law 11887
subst 11886 68 71 946 11888
subst 11853 11854 11816 11885 11889
mulS 17 8
law 11891
subst 11849 11850 11816 11890 11892
= 11844 338
addS 5 1
law 11895
refl 11814
law 11897
subst 11894 10891 9 11896 11898
subst 11845 11846 11816 11893 11899
intro 11900
gen 11901
mp 11819 11843 11902
gen 11903
gen 11904
mp 75 11813 11905
intro 11906
= 11691 9720
imp 65 11908
all 11909
= 11697 48
ind 65
= 11703 1
* 0 5
= 1 11914
spec 49 1 946
refl 48
law 11917
subst 11915 48 0 11916 11918
subst 11913 0 48 11919 11708
mp 11911 11912 11920
= 11738 1
= 11735 1
+ 64 5
* 6 17
= 1 11925
spec 62 1 946
spec 61 5 11927
refl 9720
law 11929
subst 11926 9720 11924 11928 11930
= 11735 42
refl 11733
law 11933
subst 11932 59 64 946 11934
subst 11923 11924 9720 11931 11935
subst 11922 11733 9720 11936 11741
intro 11937
gen 11938
mp 11910 11921 11939
gen 11940
mp 67 11907 11941
intro 11942
* 6 193
+ 11691 193
= 11944 11945
imp 61 11946
all 11947
+ 11697 0
= 9844 11949
ind 61
= 9848 1
+ 11703 0
= 1 11953
add0 11697
law 11955
refl 11949
law 11957
subst 11954 11949 11697 11956 11958
subst 9694 11697 11949 11959 11711
subst 11952 0 11949 11960 9852
mp 11950 11951 11961
* 168 6
= 11963 1
+ 8388 168
= 11965 1
+ 60 6
+ 69 5
+ 11968 168
= 11969 1
+ 60 5
s 11971
+ 11968 17
s 11973
= 11974 1
+ 11733 1
s 11976
+ 11735 5
s 11978
= 11979 1
+ 11733 193
+ 11735 6
= 11982 10893
refl 11981
law 11984
subst 11983 11733 11691 11744 11985
= 1 11982
addS 11733 1
law 11988
subst 11987 11981 11977 11989 11985
subst 11980 11981 11945 11986 11990
= 11974 193
+ 11968 1
+ 11749 5
= 11993 11994
+ 526 1
+ 11862 5
= 11996 11997
all 11998
spec 29 59 946
spec 11999 1 12000
spec 11995 5 12001
refl 11972
law 12003
subst 11992 11971 11976 12002 12004
subst 11975 11977 11945 11991 12005
addS 60 5
law 12007
subst 11970 11972 11945 12006 12008
= 11965 10897
subst 12010 58 60 946 9972
subst 11966 11967 11945 12009 12011
mulS 6 1
law 12013
subst 11964 9970 11945 12012 12014
intro 12015
gen 12016
mp 11948 11962 12017
gen 12018
mp 63 11943 12019
intro 12020
* 51 193
= 12022 193
imp 56 12023
all 12024
= 10535 0
ind 56
mp 12026 12027 10615
* 51 6
= 12029 1
+ 55 51
+ 217 51
= 12032 1
+ 55 0
s 12034
+ 217 0
s 12036
= 12037 1
s 55
= 218 193
refl 12039
law 12041
subst 12040 55 1 946 12042
= 12037 193
add0 55
law 12045
refl 12035
law 12047
subst 12044 12034 55 12046 12048
subst 12038 12039 193 12043 12049
addS 55 0
law 12051
subst 12033 12035 193 12050 12052
mulS 51 1
law 12054
subst 12030 12031 193 12053 12055
intro 12056
gen 12057
mp 12025 12028 12058
mp 57 12021 12059
intro 12060
= 5510 1
+ 11697 1
+ 11703 5
= 12064 1
= 12064 13
refl 12063
law 12067
subst 12066 11697 0 11708 12068
subst 12065 2 1 11677 12069
mulS 1 0
law 12071
subst 12062 12063 1 12070 12072
gen 12073
mp 54 12061 12074
intro 12075
* 0 193
= 12077 0
imp 49 12078
all 12079
* 0 0
= 12081 0
ind 49
mul0 0
law 12084
mp 12082 12083 12085
* 0 6
= 12087 1
+ 48 0
+ 11914 0
= 12090 1
add0 48
law 12092
subst 12091 48 0 946 12093
mulS 0 1
law 12095
subst 12088 12089 0 12094 12096
intro 12097
gen 12098
mp 12080 12086 12099
mp 50 12076 12100
intro 12101
= 113 25
imp 12103 4241
= 128 8
= 127 5
imp 12105 12106
all 12107
spec 40 17 946
spec 12108 5 12109
spec 12104 1 12110
= 135 1
= 10953 1
spec 14 5 8159
subst 12113 13 8 12114 946
subst 12112 42 8 12115 10989
mp 36 12111 12116
intro 12117
gen 12118
gen 12119
gen 12120
mp 47 12102 12121
intro 12122
+ 17 193
= 12124 10891
imp 12125 37
imp 38 12126
all 12127
= 8131 8163
imp 12129 104
ind 38
subst 11657 8163 1 8167 946
subst 1974 8131 1 12132 10910
intro 12133
mp 12130 12131 12134
= 10948 9
inj 25 8
law 12137
+ 112 6
= 12139 1
subst 12140 10891 9 11896 946
= 1 12139
addS 17 1
law 12143
refl 12124
law 12145
subst 12142 12124 10948 12144 12146
subst 10951 12124 9 12141 12147
mp 12136 12138 12148
mp 36 946 12149
intro 12150
intro 12151
gen 12152
mp 12128 12135 12153
gen 12154
gen 12155
mp 41 12123 12156
intro 12157
+ 112 18
= 12159 1
+ 11772 5
= 12161 1
+ 5468 1
+ 17 112
+ 12164 1
= 12165 6222
spec 5416 17 5417
spec 12166 1 12167
= 12161 13
spec 3148 5 3149
refl 19
law 12171
subst 12169 18 5468 12170 12172
subst 12162 12163 31 12168 12173
= 1 12161
+ 11772 1
= 12176 6221
spec 6246 5 6247
spec 12177 1 12178
subst 12175 19 20 12179 12172
subst 12160 19 31 12174 12180
gen 12181
gen 12182
gen 12183
mp 35 12158 12184
intro 12185
+ 17 13
+ 135 17
= 1 12188
spec 6246 1 6247
spec 5415 5 12190
refl 26
law 12192
subst 12189 26 12187 12191 12193
= 12159 113
refl 20
law 12196
subst 12195 8 13 5727 12197
subst 12160 12187 26 12194 12198
subst 12162 20 26 12199 12179
gen 12200
gen 12201
gen 12202
mp 30 12186 12203
intro 12204
+ 18 193
+ 17 10891
= 12206 12207
imp 21 12208
all 12209
+ 8 0
+ 5 8163
= 12211 12212
ind 21
+ 18 0
= 12215 1
= 18 25
= 1 8131
refl 8163
law 12219
subst 12218 8163 1 8167 12220
refl 8
law 12222
subst 12217 1 8163 12221 12223
add0 8
law 12225
subst 12216 8 12212 12224 12226
mp 12213 12214 12227
+ 11772 6
= 12229 1
s 19
s 12161
= 12232 1
s 20
s 12159
= 12235 1
+ 17 9
+ 112 11847
= 12238 113
= 1 10905
subst 12240 10891 9 11896 10921
refl 12237
law 12242
subst 12239 9 10891 12241 12243
= 1 12238
addS 17 8
law 12246
subst 12245 12237 12234 12247 12243
subst 12236 12237 12207 12244 12248
= 12232 193
refl 12231
law 12251
subst 12250 19 20 946 12252
subst 12233 12234 12207 12249 12253
addS 18 1
law 12255
subst 12230 12231 12207 12254 12256
intro 12257
gen 12258
mp 12210 12228 12259
gen 12260
gen 12261
mp 24 12205 12262
intro 12263
= 10891 8101
imp 14 12265
all 12266
= 8163 2
ind 14
+ 0 5
= 1 12270
refl 2
law 12272
subst 12271 2 1 11677 12273
subst 11655 1 2 12274 8167
mp 12268 12269 12275
= 11847 1
s 13
= 1 8104
spec 11 1 946
spec 10 5 12280
subst 12279 8101 12278 12281 8179
= 11847 193
refl 9
law 12284
subst 12283 8 13 946 12285
subst 12277 12278 8101 12282 12286
subst 10906 9 8101 12287 11896
intro 12288
gen 12289
mp 12267 12276 12290
gen 12291
mp 16 12264 12292
intro 12293
+ 6 193
s 10891
= 12295 12296
imp 10 12297
all 12298
+ 193 0
= 12300 8164
ind 10
+ 6 0
= 12303 1
subst 10842 1 8163 12221 10867
add0 193
law 12306
subst 12304 193 8164 12305 12307
mp 12301 12302 12308
+ 168 6
= 12310 1
s 7
s 8107
= 12313 1
s 9
s 11847
= 12316 193
refl 12315
law 12318
subst 12317 9 10891 12241 12319
= 12313 193
refl 12312
law 12322
subst 12321 7 9 946 12323
subst 12314 12315 12296 12320 12324
addS 6 1
law 12326
subst 12311 12312 12296 12325 12327
intro 12328
gen 12329
mp 12299 12309 12330
gen 12331
mp 12 12294 12332
intro 12333
+ 0 193
= 12335 193
imp 3 12336
all 12337
= 10632 0
ind 3
mp 12339 12340 10634
+ 0 6
= 12342 1
s 2
s 12270
= 12345 193
refl 12344
law 12347
subst 12346 2 1 946 12348
addS 0 1
law 12350
subst 12343 12344 193 12349 12351
intro 12352
gen 12353
mp 12338 12341 12354
mp 4 12334 12355"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 3 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ (((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) :=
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
