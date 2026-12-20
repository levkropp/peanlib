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
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 5
+ 23 3
= 24 0
imp 25 9
all 26
imp 27 9
s 13
+ 29 3
v n3
s 31
v n4
* 32 33
s 34
= 30 35
imp 36 9
all 37
imp 38 9
v n5
* 3 35
+ 41 13
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
+ 32 3
s 40
* 51 5
s 52
= 50 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 31
= 13 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
v n6
= 24 67
imp 68 9
all 69
imp 70 9
v n13
* 51 72
s 73
= 30 74
imp 75 9
all 76
imp 77 9
v n14
* 3 74
+ 80 13
= 79 81
imp 82 9
all 83
imp 84 9
imp 85 9
imp 78 86
imp 87 9
v n10
s 89
* 90 72
s 91
= 24 92
imp 93 9
all 94
imp 95 9
* 3 92
+ 97 5
= 79 98
imp 99 9
all 100
imp 101 9
imp 102 9
imp 96 103
imp 104 9
+ 5 13
= 106 3
imp 107 9
+ 3 13
= 109 5
imp 108 110
imp 111 9
imp 105 112
imp 113 9
imp 114 9
imp 88 115
imp 116 9
imp 117 9
all 118
imp 119 9
imp 120 9
all 121
imp 122 9
* 13 5
s 124
+ 125 3
s 32
* 127 33
s 128
= 126 129
imp 130 9
all 131
imp 132 9
* 3 129
+ 134 124
= 40 135
imp 136 9
all 137
imp 138 9
imp 139 9
imp 133 140
imp 141 9
imp 142 9
imp 123 143
imp 144 9
imp 145 9
imp 49 146
imp 147 9
imp 148 9
all 149
imp 150 9
imp 151 9
all 152
imp 153 9
imp 71 154
all 155
imp 156 9
imp 66 157
imp 158 9
imp 159 9
imp 22 160
imp 161 9
imp 162 9
all 163
imp 164 9
imp 165 9
all 166
imp 167 9
imp 168 143
imp 169 9
imp 170 9
imp 49 171
imp 172 9
imp 173 9
all 174
imp 175 9
imp 176 9
all 177
imp 178 9
imp 28 179
all 180
imp 181 9
imp 22 182
imp 183 9
imp 184 9
imp 22 185
imp 186 9
imp 187 9
all 188
imp 189 9
imp 190 9
all 191
imp 192 9
all 193
all 194"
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
+ 5 25
= 20 26
all 27
all 28
all 29
= 25 8
= 17 5
imp 31 32
all 33
all 34
all 35
+ 1 17
= 37 13
imp 38 32
all 39
all 40
all 41
* 0 1
= 43 0
all 44
s 0
* 46 1
= 47 1
all 48
= 2 5
bot
imp 50 51
all 52
imp 53 51
all 54
= 5 1
= 25 5
imp 57 51
all 58
imp 59 51
imp 56 60
all 61
all 62
v n3
+ 64 1
= 65 17
imp 66 51
all 67
imp 68 51
= 65 5
imp 70 51
all 71
imp 72 51
imp 60 73
imp 69 74
all 75
all 76
all 77
= 7 5
imp 79 51
all 80
imp 81 51
imp 82 51
all 83
s 46
+ 85 1
* 46 5
s 87
= 86 88
imp 89 51
all 90
imp 91 51
* 1 88
+ 93 46
= 46 94
imp 95 51
all 96
imp 97 51
imp 98 51
imp 92 99
imp 100 51
= 7 0
imp 102 51
all 103
imp 104 51
s 17
+ 106 1
s 64
v n4
* 108 109
s 110
= 107 111
imp 112 51
all 113
imp 114 51
* 1 111
+ 116 17
= 46 117
imp 118 51
all 119
imp 120 51
imp 121 51
imp 115 122
imp 123 51
= 17 94
imp 125 51
all 126
imp 127 51
imp 128 51
imp 92 129
imp 130 51
+ 108 1
v n5
s 133
* 134 5
s 135
= 132 136
imp 137 51
all 138
imp 139 51
* 1 136
+ 141 64
= 17 142
imp 143 51
all 144
imp 145 51
imp 146 51
imp 140 147
imp 148 51
v n6
= 7 150
imp 151 51
all 152
imp 153 51
= 133 117
imp 155 51
all 156
imp 157 51
imp 158 51
imp 115 159
imp 160 51
v n12
* 134 162
s 163
= 107 164
imp 165 51
all 166
imp 167 51
v n13
* 1 164
+ 170 17
= 169 171
imp 172 51
all 173
imp 174 51
imp 175 51
imp 168 176
imp 177 51
v n10
s 179
* 180 162
s 181
= 7 182
imp 183 51
all 184
imp 185 51
* 1 182
+ 187 5
= 169 188
imp 189 51
all 190
imp 191 51
imp 192 51
imp 186 193
imp 194 51
+ 5 17
= 196 1
imp 197 51
= 37 5
imp 198 199
imp 200 51
imp 195 201
imp 202 51
imp 203 51
imp 178 204
imp 205 51
imp 206 51
all 207
imp 208 51
imp 209 51
all 210
imp 211 51
* 17 5
s 213
+ 214 1
s 108
* 216 109
s 217
= 215 218
imp 219 51
all 220
imp 221 51
* 1 218
+ 223 213
= 133 224
imp 225 51
all 226
imp 227 51
imp 228 51
imp 222 229
imp 230 51
imp 231 51
imp 212 232
imp 233 51
imp 234 51
imp 161 235
imp 236 51
imp 237 51
all 238
imp 239 51
imp 240 51
all 241
imp 242 51
imp 154 243
all 244
imp 245 51
imp 149 246
imp 247 51
imp 248 51
imp 131 249
imp 250 51
imp 251 51
all 252
imp 253 51
imp 254 51
all 255
imp 256 51
= 46 224
imp 258 51
all 259
imp 260 51
imp 261 51
imp 222 262
imp 263 51
imp 264 51
imp 257 265
imp 266 51
imp 267 51
imp 124 268
imp 269 51
imp 270 51
all 271
imp 272 51
imp 273 51
all 274
imp 275 51
imp 105 276
all 277
imp 278 51
imp 101 279
imp 280 51
imp 281 51
imp 101 282
imp 283 51
imp 284 51
all 285
imp 286 51
* 134 169
s 288
= 107 289
imp 290 51
all 291
imp 292 51
v n14
* 1 289
+ 295 17
= 294 296
imp 297 51
all 298
imp 299 51
imp 300 51
imp 293 301
imp 302 51
* 180 169
s 304
= 7 305
imp 306 51
all 307
imp 308 51
* 1 305
+ 310 5
= 294 311
imp 312 51
all 313
imp 314 51
imp 315 51
imp 309 316
imp 317 51
imp 318 201
imp 319 51
imp 320 51
imp 303 321
imp 322 51
imp 323 51
all 324
imp 325 51
imp 326 51
all 327
imp 328 51
imp 329 232
imp 330 51
imp 331 51
imp 161 332
imp 333 51
imp 334 51
all 335
imp 336 51
imp 337 51
all 338
imp 339 51
imp 154 340
all 341
imp 342 51
imp 149 343
imp 344 51
imp 345 51
imp 131 346
imp 347 51
imp 348 51
all 349
imp 350 51
imp 351 51
all 352
imp 353 51
imp 354 232
imp 355 51
imp 356 51
imp 161 357
imp 358 51
imp 359 51
all 360
imp 361 51
imp 362 51
all 363
imp 364 51
imp 105 365
all 366
imp 367 51
imp 131 368
imp 369 51
imp 370 51
imp 131 371
imp 372 51
imp 373 51
all 374
imp 375 51
imp 376 51
hyp
spec 377 46 378
* 46 46
s 380
= 86 381
imp 382 51
all 383
imp 384 51
* 1 381
+ 386 46
= 46 387
imp 388 51
all 389
imp 390 51
imp 391 51
imp 385 392
imp 393 51
* 108 46
s 395
= 107 396
imp 397 51
all 398
imp 399 51
* 1 396
+ 401 17
= 46 402
imp 403 51
all 404
imp 405 51
imp 406 51
imp 400 407
imp 408 51
v n11
* 134 410
s 411
= 107 412
imp 413 51
all 414
imp 415 51
* 1 412
+ 417 17
= 162 418
imp 419 51
all 420
imp 421 51
imp 422 51
imp 416 423
imp 424 51
* 180 410
s 426
= 7 427
imp 428 51
all 429
imp 430 51
* 1 427
+ 432 5
= 162 433
imp 434 51
all 435
imp 436 51
imp 437 51
imp 431 438
imp 439 51
imp 440 201
imp 441 51
imp 442 51
imp 425 443
imp 444 51
imp 445 51
all 446
imp 447 51
imp 448 51
all 449
imp 450 51
imp 451 232
imp 452 51
imp 453 51
imp 161 454
imp 455 51
imp 456 51
all 457
imp 458 51
imp 459 51
all 460
imp 461 51
imp 154 462
all 463
imp 464 51
imp 149 465
imp 466 51
imp 467 51
imp 131 468
imp 469 51
imp 470 51
all 471
imp 472 51
imp 473 51
all 474
imp 475 51
* 216 46
s 477
= 215 478
imp 479 51
all 480
imp 481 51
* 1 478
+ 483 213
= 46 484
imp 485 51
all 486
imp 487 51
imp 488 51
imp 482 489
imp 490 51
imp 491 51
imp 476 492
imp 493 51
imp 494 51
imp 409 495
imp 496 51
imp 497 51
all 498
imp 499 51
imp 500 51
all 501
imp 502 51
imp 105 503
all 504
imp 505 51
imp 394 506
imp 507 51
imp 508 51
imp 394 509
imp 510 51
spec 285 46 378
= 85 381
= 85 1
= 86 5
imp 515 51
all 516
imp 517 51
imp 514 518
spec 62 85 378
spec 519 381 520
+ 46 46
= 1 381
= 381 1
= 1 522
= 522 1
+ 46 0
s 527
s 1
= 528 529
add0 46
law 531
refl 528
law 533
subst 530 527 46 532 534
addS 46 0
law 536
subst 526 528 85 535 537
refl 522
law 539
subst 525 522 85 538 540
= 381 529
spec 48 46 378
refl 381
law 544
subst 542 380 46 543 545
subst 524 85 522 541 546
subst 523 381 522 547 545
subst 514 522 381 548 541
mp 513 521 549
mp 385 378 550
* 0 381
+ 552 46
= 46 553
spec 389 0 378
= 1 553
= 553 1
+ 0 46
spec 3 46 378
+ 1 46
= 553 560
= 552 1
* 0 522
spec 44 522 378
= 552 43
refl 552
law 566
subst 565 381 522 547 567
subst 562 563 0 564 568
refl 553
law 570
subst 561 552 0 569 571
subst 557 558 46 559 572
subst 556 553 46 573 571
mp 554 555 574
intro 575
mp 391 551 576
intro 577
mp 394 378 578
spec 83 1 378
= 107 0
imp 581 51
all 582
imp 583 51
= 107 5
imp 585 51
all 586
imp 587 51
imp 54 588
imp 584 589
= 132 17
imp 591 51
all 592
imp 593 51
= 132 5
imp 595 51
all 596
imp 597 51
imp 60 598
imp 594 599
all 600
spec 77 529 378
spec 601 0 602
spec 590 1 603
mp 105 604 378
spec 54 1 378
mp 54 605 606
mp 82 580 607
intro 608
dne 609
intro 610
gen 611
mp 505 579 612
intro 613
mp 508 579 614
intro 615
mp 511 512 616
intro 617
mp 287 379 618
intro 619
gen 620
gen 621
intro 622
= 529 0
nz 1
law 625
+ 5 529
+ 5 0
= 627 628
+ 1 6
+ 1 0
= 630 631
= 6 0
imp 632 633
+ 1 106
= 635 13
= 106 5
imp 636 637
all 638
spec 41 529 378
spec 639 0 640
spec 634 5 641
+ 17 6
= 643 1
+ 106 5
= 645 1
+ 17 0
= 1 647
add0 5
law 649
refl 628
law 651
subst 648 628 5 650 652
subst 646 5 628 653 378
+ 46 13
= 1 645
+ 46 5
+ 657 1
+ 46 17
+ 659 5
= 660 1
+ 46 8
+ 46 18
+ 46 1
= 663 664
= 25 37
spec 15 5 378
spec 666 1 667
refl 662
law 669
subst 665 8 13 668 670
+ 659 1
+ 46 25
= 672 673
= 658 662
all 675
spec 23 46 378
spec 676 5 677
spec 674 1 678
subst 661 662 655 671 679
= 645 13
= 106 1
+ 5 46
spec 666 46 667
+ 17 46
= 1 685
= 685 1
s 628
s 647
= 689 529
refl 688
law 691
subst 690 628 5 650 692
addS 5 0
law 694
subst 687 688 6 693 695
refl 683
law 697
subst 686 683 6 696 698
subst 682 683 657 684 699
refl 7
law 701
subst 681 6 657 700 702
subst 646 658 655 680 703
subst 656 7 655 704 702
+ 5 664
+ 17 657
= 707 1
+ 17 664
= 709 673
+ 64 8
+ 5 65
= 711 712
all 713
spec 29 5 378
spec 714 46 715
spec 710 1 716
subst 708 662 655 671 717
= 643 25
= 6 1
spec 15 1 378
spec 14 46 721
= 1 683
= 683 1
s 631
= 688 529
add0 1
law 727
refl 725
law 729
subst 726 631 1 728 730
addS 1 0
law 732
subst 724 725 529 731 733
refl 560
law 735
subst 723 560 529 734 736
subst 720 560 664 722 737
refl 627
law 739
subst 719 529 664 738 740
subst 644 706 655 718 741
subst 644 655 7 705 742
subst 644 7 628 654 743
mp 629 642 744
mp 624 626 745
mp 51 378 746
intro 747
gen 748
mp 81 378 749
intro 750
dne 751
intro 752
gen 753
mp 84 623 754
intro 755
+ 109 1
= 757 17
imp 758 51
all 759
imp 760 51
+ 133 1
= 762 64
imp 763 51
all 764
imp 765 51
+ 109 8
= 767 17
spec 764 8 378
+ 133 18
= 770 1
= 1 64
+ 109 5
= 1 773
refl 65
law 775
subst 774 65 17 378 776
refl 17
law 778
subst 772 17 65 777 779
= 770 13
= 1 109
+ 133 17
= 1 783
refl 773
law 785
subst 784 773 64 378 786
refl 64
law 788
subst 782 64 773 787 789
+ 5 109
+ 1 791
+ 773 1
+ 783 5
= 1 794
= 794 1
+ 791 1
+ 17 133
+ 798 5
= 799 1
+ 1 109
+ 5 801
spec 714 1 715
spec 27 109 803
+ 5 757
+ 133 5
+ 17 806
= 807 25
+ 1 133
= 762 809
spec 15 109 378
spec 810 1 811
refl 805
law 813
subst 808 757 801 812 814
+ 798 1
+ 17 762
= 816 817
+ 64 5
+ 819 1
= 820 711
all 821
spec 23 5 378
spec 822 109 823
spec 818 1 824
subst 800 805 802 815 825
subst 800 802 792 804 826
= 794 13
spec 810 5 811
refl 793
law 830
subst 828 773 791 829 831
subst 796 797 792 827 832
subst 795 793 792 833 831
+ 109 13
+ 133 196
= 836 1
+ 1 773
+ 5 783
= 839 8
refl 838
law 841
subst 840 773 791 829 842
+ 133 8
+ 5 762
= 844 845
+ 150 8
+ 150 1
+ 5 848
= 847 849
all 850
spec 29 109 378
spec 851 1 852
spec 846 5 853
subst 837 838 792 843 854
= 770 762
refl 767
law 857
subst 856 8 13 668 858
subst 771 835 792 855 859
subst 771 792 793 834 860
subst 781 773 64 790 861
subst 771 65 17 780 862
mp 768 769 863
intro 864
mp 766 378 865
intro 866
gen 867
mp 68 378 868
intro 869
dne 870
mp 761 378 871
intro 872
gen 873
mp 68 378 874
intro 875
dne 876
intro 877
intro 878
gen 879
gen 880
gen 881
mp 78 756 882
intro 883
= 628 1
spec 58 0 378
= 647 1
subst 887 5 1 378 650
mp 885 886 888
intro 889
intro 890
gen 891
gen 892
mp 63 884 893
intro 894
spec 52 1 378
spec 3 1 378
mp 3 896 897
intro 898
gen 899
mp 55 895 900
intro 901
* 46 529
= 903 529
imp 48 904
all 905
* 46 0
= 907 0
ind 48
mul0 46
law 910
mp 908 909 911
* 46 6
= 913 1
+ 47 46
+ 87 46
= 916 1
+ 47 0
s 918
+ 87 0
s 920
= 921 1
s 47
= 88 529
refl 923
law 925
subst 924 47 1 378 926
= 921 529
add0 47
law 929
refl 919
law 931
subst 928 918 47 930 932
subst 922 923 529 927 933
addS 47 0
law 935
subst 917 919 529 934 936
mulS 46 1
law 938
subst 914 915 529 937 939
intro 940
gen 941
mp 906 912 942
mp 49 902 943
intro 944
* 0 529
= 946 0
imp 44 947
all 948
* 0 0
= 950 0
ind 44
mul0 0
law 953
mp 951 952 954
* 0 6
= 956 1
+ 43 0
* 0 5
+ 959 0
= 960 1
add0 43
law 962
subst 961 43 0 378 963
mulS 0 1
law 965
subst 957 958 0 964 966
intro 967
gen 968
mp 949 955 969
mp 45 945 970
intro 971
= 65 25
= 64 17
imp 973 974
= 757 8
= 109 5
imp 976 977
all 978
spec 35 17 378
spec 979 5 980
spec 975 1 981
= 819 1
+ 5 64
= 984 1
spec 14 5 721
subst 985 13 8 986 378
+ 1 64
= 65 988
spec 15 17 378
spec 989 1 990
subst 983 37 8 987 991
mp 31 982 992
intro 993
gen 994
gen 995
gen 996
mp 42 972 997
intro 998
+ 17 529
= 1000 627
imp 1001 32
imp 33 1002
all 1003
= 628 631
imp 1005 56
ind 33
= 17 1
subst 887 631 1 728 378
subst 1008 628 1 1009 653
intro 1010
mp 1006 1007 1011
s 25
= 1013 9
inj 25 8
law 1015
s 819
= 1017 1
+ 64 6
= 1019 1
addS 5 1
law 1021
subst 1020 627 9 1022 378
= 1 1019
addS 17 1
law 1025
refl 1000
law 1027
subst 1024 1000 1013 1026 1028
subst 1018 1000 9 1023 1029
mp 1014 1016 1030
mp 31 378 1031
intro 1032
intro 1033
gen 1034
mp 1004 1012 1035
gen 1036
gen 1037
mp 36 999 1038
intro 1039
+ 64 18
= 1041 1
+ 64 17
+ 1043 5
= 1044 1
+ 196 1
+ 17 64
+ 1047 1
+ 17 65
= 1048 1049
spec 822 17 823
spec 1050 1 1051
= 1044 13
spec 989 5 990
refl 19
law 1055
subst 1053 18 196 1054 1056
subst 1045 1046 26 1052 1057
= 1 1044
+ 1043 1
+ 64 25
= 1060 1061
= 793 767
all 1063
spec 23 17 378
spec 1064 5 1065
spec 1062 1 1066
subst 1059 19 20 1067 1056
subst 1042 19 26 1058 1068
gen 1069
gen 1070
gen 1071
mp 30 1040 1072
intro 1073
+ 18 529
+ 17 627
= 1075 1076
imp 21 1077
all 1078
+ 8 0
+ 5 631
= 1080 1081
ind 21
+ 18 0
= 1084 1
= 18 25
= 1 628
refl 631
law 1088
subst 1087 631 1 728 1089
refl 8
law 1091
subst 1086 1 631 1090 1092
add0 8
law 1094
subst 1085 8 1081 1093 1095
mp 1082 1083 1096
+ 1043 6
= 1098 1
s 19
s 1044
= 1101 1
s 20
s 1041
= 1104 1
+ 17 9
s 18
+ 64 1107
= 1108 65
= 1 643
subst 1110 627 9 1022 740
refl 1106
law 1112
subst 1109 9 627 1111 1113
= 1 1108
addS 17 8
law 1116
subst 1115 1106 1103 1117 1113
subst 1105 1106 1076 1114 1118
= 1101 529
refl 1100
law 1121
subst 1120 19 20 378 1122
subst 1102 1103 1076 1119 1123
addS 18 1
law 1125
subst 1099 1100 1076 1124 1126
intro 1127
gen 1128
mp 1079 1097 1129
gen 1130
gen 1131
mp 24 1074 1132
intro 1133
+ 529 5
= 627 1135
imp 14 1136
all 1137
= 631 2
ind 14
+ 0 5
= 1 1141
refl 2
law 1143
subst 1142 2 1 897 1144
subst 885 1 2 1145 728
mp 1139 1140 1146
= 1107 1
s 13
+ 6 17
= 1 1150
spec 11 1 378
spec 10 5 1152
refl 1135
law 1154
subst 1151 1135 1149 1153 1155
= 1107 529
refl 9
law 1158
subst 1157 8 13 378 1159
subst 1148 1149 1135 1156 1160
subst 644 9 1135 1161 1022
intro 1162
gen 1163
mp 1138 1147 1164
gen 1165
mp 16 1134 1166
intro 1167
+ 6 529
s 627
= 1169 1170
imp 10 1171
all 1172
+ 529 0
= 1174 725
ind 10
+ 6 0
= 1177 1
= 6 529
refl 529
law 1180
subst 1179 1 631 1090 1181
add0 529
law 1183
subst 1178 529 725 1182 1184
mp 1175 1176 1185
+ 106 6
= 1187 1
s 7
s 645
= 1190 1
s 9
s 1107
= 1193 529
refl 1192
law 1195
subst 1194 9 627 1111 1196
= 1190 529
refl 1189
law 1199
subst 1198 7 9 378 1200
subst 1191 1192 1170 1197 1201
addS 6 1
law 1203
subst 1188 1189 1170 1202 1204
intro 1205
gen 1206
mp 1173 1186 1207
gen 1208
mp 12 1168 1209
intro 1210
+ 0 529
= 1212 529
imp 3 1213
all 1214
+ 0 0
= 1216 0
ind 3
add0 0
law 1219
mp 1217 1218 1220
+ 0 6
= 1222 1
s 2
s 1141
= 1225 529
refl 1224
law 1227
subst 1226 2 1 378 1228
addS 0 1
law 1230
subst 1223 1224 529 1229 1231
intro 1232
gen 1233
mp 1215 1221 1234
mp 4 1211 1235"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = 0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n4) * n1))) + n13)) → False)) → False) → False)) → False) → (((((n12 + n11) = n13) → False) → ((n13 + n11) = n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ (n5 * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n6))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = 0)) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n4)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n4) * n1))) + n13)))) ∧ ((((n12 + n11) = n13) → False) → ((n13 + n11) = n12)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n11))))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ (n5 * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * n6))))))))))))))))) :=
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
