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
v n3
s 23
+ 24 3
v n4
s 26
s 27
* 28 5
s 29
= 25 30
imp 31 9
all 32
imp 33 9
* 3 30
+ 35 23
= 13 36
imp 37 9
all 38
imp 39 9
imp 40 9
imp 34 41
imp 42 9
s 5
+ 44 3
v n5
s 46
= 45 47
imp 48 9
all 49
imp 50 9
s 13
+ 52 3
* 24 26
s 54
= 53 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 13
= 46 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
* 47 5
s 69
= 25 70
imp 71 9
all 72
imp 73 9
* 3 70
+ 75 23
= 13 76
imp 77 9
all 78
imp 79 9
imp 80 9
imp 74 81
imp 82 9
v n6
= 45 84
imp 85 9
all 86
imp 87 9
v n15
* 47 89
s 90
= 53 91
imp 92 9
all 93
imp 94 9
v n16
* 3 91
+ 97 13
= 96 98
imp 99 9
all 100
imp 101 9
imp 102 9
imp 95 103
imp 104 9
v n10
s 106
* 107 89
s 108
= 45 109
imp 110 9
all 111
imp 112 9
* 3 109
+ 114 5
= 96 115
imp 116 9
all 117
imp 118 9
imp 119 9
imp 113 120
imp 121 9
+ 5 13
= 123 3
imp 124 9
+ 3 13
= 126 5
imp 125 127
imp 128 9
imp 122 129
imp 130 9
imp 131 9
imp 105 132
imp 133 9
imp 134 9
all 135
imp 136 9
imp 137 9
all 138
imp 139 9
* 13 5
s 141
+ 142 3
s 24
* 144 26
s 145
= 143 146
imp 147 9
all 148
imp 149 9
* 3 146
+ 151 141
= 46 152
imp 153 9
all 154
imp 155 9
imp 156 9
imp 150 157
imp 158 9
imp 159 9
imp 140 160
imp 161 9
imp 162 9
imp 68 163
imp 164 9
imp 165 9
all 166
imp 167 9
imp 168 9
all 169
imp 170 9
imp 88 171
all 172
imp 173 9
imp 83 174
imp 175 9
imp 176 9
imp 22 177
imp 178 9
imp 179 9
all 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 185 160
imp 186 9
imp 187 9
imp 68 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 51 196
all 197
imp 198 9
imp 43 199
imp 200 9
imp 201 9
imp 22 202
imp 203 9
imp 204 9
all 205
imp 206 9
imp 207 9
all 208
imp 209 9
+ 27 3
s 84
* 212 5
s 213
= 211 214
imp 215 9
all 216
imp 217 9
* 3 214
+ 219 26
= 13 220
imp 221 9
all 222
imp 223 9
imp 224 9
imp 218 225
imp 226 9
v n7
= 45 228
imp 229 9
all 230
imp 231 9
v n17
* 47 233
s 234
= 53 235
imp 236 9
all 237
imp 238 9
v n18
* 3 235
+ 241 13
= 240 242
imp 243 9
all 244
imp 245 9
imp 246 9
imp 239 247
imp 248 9
* 107 233
s 250
= 45 251
imp 252 9
all 253
imp 254 9
* 3 251
+ 256 5
= 240 257
imp 258 9
all 259
imp 260 9
imp 261 9
imp 255 262
imp 263 9
imp 264 129
imp 265 9
imp 266 9
imp 249 267
imp 268 9
imp 269 9
all 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 160
imp 276 9
imp 277 9
imp 68 278
imp 279 9
imp 280 9
all 281
imp 282 9
imp 283 9
all 284
imp 285 9
imp 88 286
all 287
imp 288 9
imp 83 289
imp 290 9
imp 291 9
imp 22 292
imp 293 9
imp 294 9
all 295
imp 296 9
imp 297 9
all 298
imp 299 9
imp 300 160
imp 301 9
imp 302 9
imp 68 303
imp 304 9
imp 305 9
all 306
imp 307 9
imp 308 9
all 309
imp 310 9
imp 232 311
all 312
imp 313 9
imp 227 314
imp 315 9
imp 316 9
imp 22 317
imp 318 9
imp 319 9
all 320
imp 321 9
imp 322 9
all 323
imp 324 9
= 25 214
imp 326 9
all 327
imp 328 9
+ 219 23
= 13 330
imp 331 9
all 332
imp 333 9
imp 334 9
imp 329 335
imp 336 9
v n12
* 47 338
s 339
= 53 340
imp 341 9
all 342
imp 343 9
v n13
* 3 340
+ 346 13
= 345 347
imp 348 9
all 349
imp 350 9
imp 351 9
imp 344 352
imp 353 9
v n11
s 355
* 356 338
s 357
= 45 358
imp 359 9
all 360
imp 361 9
* 3 358
+ 363 5
= 345 364
imp 365 9
all 366
imp 367 9
imp 368 9
imp 362 369
imp 370 9
imp 371 129
imp 372 9
imp 373 9
imp 354 374
imp 375 9
imp 376 9
all 377
imp 378 9
imp 379 9
all 380
imp 381 9
imp 382 160
imp 383 9
imp 384 9
imp 68 385
imp 386 9
imp 387 9
all 388
imp 389 9
imp 390 9
all 391
imp 392 9
imp 232 393
all 394
imp 395 9
imp 337 396
imp 397 9
imp 398 9
imp 22 399
imp 400 9
imp 401 9
all 402
imp 403 9
imp 404 9
all 405
imp 406 9
* 5 3
= 13 408
imp 409 9
imp 407 410
imp 411 9
imp 412 9
imp 325 413
imp 414 9
imp 415 9
all 416
imp 417 9
imp 418 9
all 419
imp 420 9
imp 210 421
all 422
all 423
all 424
all 425"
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
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
s 51
+ 329 1
* 51 5
s 331
= 330 332
imp 333 89
all 334
imp 335 89
* 1 332
+ 337 51
= 17 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
+ 234 1
s 211
* 347 5
s 348
= 346 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 112
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 7 214
imp 363 89
all 364
imp 365 89
* 214 5
s 367
= 346 368
imp 369 89
all 370
imp 371 89
* 1 368
+ 373 112
= 17 374
imp 375 89
all 376
imp 377 89
imp 378 89
imp 372 379
imp 380 89
v n6
= 7 382
imp 383 89
all 384
imp 385 89
v n15
* 214 387
s 388
= 160 389
imp 390 89
all 391
imp 392 89
v n16
* 1 389
+ 395 17
= 394 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 393 401
imp 402 89
v n10
s 404
* 405 387
s 406
= 7 407
imp 408 89
all 409
imp 410 89
* 1 407
+ 412 5
= 394 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
+ 5 17
= 421 1
imp 422 89
= 42 5
imp 423 424
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 403 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
s 69
+ 438 1
s 234
* 440 127
s 441
= 439 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 69
= 213 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
imp 455 89
imp 437 456
imp 457 89
imp 458 89
imp 309 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 386 467
all 468
imp 469 89
imp 381 470
imp 471 89
imp 472 89
imp 345 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 456
imp 482 89
imp 483 89
imp 309 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 489 89
all 490
imp 491 89
imp 366 492
all 493
imp 494 89
imp 362 495
imp 496 89
imp 497 89
imp 345 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 503 89
all 504
hyp
v n7
s 507
* 508 5
s 509
= 212 510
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
v n8
= 7 524
imp 525 89
all 526
imp 527 89
v n18
* 214 529
s 530
= 160 531
imp 532 89
all 533
imp 534 89
v n19
* 1 531
+ 537 17
= 536 538
imp 539 89
all 540
imp 541 89
imp 542 89
imp 535 543
imp 544 89
* 405 529
s 546
= 7 547
imp 548 89
all 549
imp 550 89
* 1 547
+ 552 5
= 536 553
imp 554 89
all 555
imp 556 89
imp 557 89
imp 551 558
imp 559 89
imp 560 426
imp 561 89
imp 562 89
imp 545 563
imp 564 89
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 456
imp 572 89
imp 573 89
imp 309 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
imp 386 582
all 583
imp 584 89
imp 381 585
imp 586 89
imp 587 89
imp 345 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
imp 596 456
imp 597 89
imp 598 89
imp 309 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 604 89
all 605
imp 606 89
imp 528 607
all 608
imp 609 89
imp 523 610
imp 611 89
imp 612 89
imp 345 613
imp 614 89
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
= 346 510
imp 622 89
all 623
imp 624 89
+ 515 112
= 17 626
imp 627 89
all 628
imp 629 89
imp 630 89
imp 625 631
imp 632 89
v n13
* 214 634
s 635
= 160 636
imp 637 89
all 638
imp 639 89
v n14
* 1 636
+ 642 17
= 641 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 640 648
imp 649 89
v n12
s 651
* 652 634
s 653
= 7 654
imp 655 89
all 656
imp 657 89
* 1 654
+ 659 5
= 641 660
imp 661 89
all 662
imp 663 89
imp 664 89
imp 658 665
imp 666 89
imp 667 426
imp 668 89
imp 669 89
imp 650 670
imp 671 89
imp 672 89
all 673
imp 674 89
imp 675 89
all 676
imp 677 89
imp 678 456
imp 679 89
imp 680 89
imp 309 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 528 689
all 690
imp 691 89
imp 633 692
imp 693 89
imp 694 89
imp 345 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
all 701
imp 702 89
= 112 59
imp 704 89
imp 703 705
imp 706 89
imp 707 89
imp 621 708
imp 709 89
imp 710 89
all 711
imp 712 89
imp 713 89
all 714
imp 715 89
s 524
* 717 5
s 718
= 212 719
imp 720 89
all 721
imp 722 89
* 1 719
+ 724 127
= 17 725
imp 726 89
all 727
imp 728 89
imp 729 89
imp 723 730
imp 731 89
v n9
= 7 733
imp 734 89
all 735
imp 736 89
* 214 536
s 738
= 160 739
imp 740 89
all 741
imp 742 89
v n20
* 1 739
+ 745 17
= 744 746
imp 747 89
all 748
imp 749 89
imp 750 89
imp 743 751
imp 752 89
* 405 536
s 754
= 7 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 5
= 744 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
imp 768 426
imp 769 89
imp 770 89
imp 753 771
imp 772 89
imp 773 89
all 774
imp 775 89
imp 776 89
all 777
imp 778 89
imp 779 456
imp 780 89
imp 781 89
imp 309 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 386 790
all 791
imp 792 89
imp 381 793
imp 794 89
imp 795 89
imp 345 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 456
imp 805 89
imp 806 89
imp 309 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
imp 737 815
all 816
imp 817 89
imp 732 818
imp 819 89
imp 820 89
imp 345 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 826 89
all 827
imp 828 89
= 346 719
imp 830 89
all 831
imp 832 89
+ 724 112
= 17 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 833 839
imp 840 89
* 214 641
s 842
= 160 843
imp 844 89
all 845
imp 846 89
* 1 843
+ 848 17
= 387 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 847 854
imp 855 89
s 634
* 857 641
s 858
= 7 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 5
= 387 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 426
imp 873 89
imp 874 89
imp 856 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 456
imp 884 89
imp 885 89
imp 309 886
imp 887 89
imp 888 89
all 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 737 894
all 895
imp 896 89
imp 841 897
imp 898 89
imp 899 89
imp 345 900
imp 901 89
imp 902 89
all 903
imp 904 89
imp 905 89
all 906
imp 907 89
= 127 59
imp 909 89
imp 908 910
imp 911 89
imp 912 89
imp 829 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
s 382
* 922 112
s 923
= 160 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 17
= 127 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
s 922
* 938 112
s 939
= 439 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 69
= 127 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 908 954
imp 955 89
imp 956 89
imp 937 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
= 212 211
imp 965 89
all 966
imp 967 89
spec 493 112 506
spec 92 234 506
mp 968 969 970
s 733
* 972 5
s 973
= 212 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 127
= 17 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
= 7 404
imp 988 89
all 989
imp 990 89
* 214 744
s 992
= 160 993
imp 994 89
all 995
imp 996 89
v n21
* 1 993
+ 999 17
= 998 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 997 1005
imp 1006 89
* 405 744
s 1008
= 7 1009
imp 1010 89
all 1011
imp 1012 89
* 1 1009
+ 1014 5
= 998 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1013 1020
imp 1021 89
imp 1022 426
imp 1023 89
imp 1024 89
imp 1007 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
imp 1033 456
imp 1034 89
imp 1035 89
imp 309 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 386 1044
all 1045
imp 1046 89
imp 381 1047
imp 1048 89
imp 1049 89
imp 345 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 456
imp 1059 89
imp 1060 89
imp 309 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 991 1069
all 1070
imp 1071 89
imp 987 1072
imp 1073 89
imp 1074 89
imp 345 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
= 346 974
imp 1084 89
all 1085
imp 1086 89
+ 979 112
= 17 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1087 1093
imp 1094 89
s 641
* 1096 387
s 1097
= 7 1098
imp 1099 89
all 1100
imp 1101 89
* 1 1098
+ 1103 5
= 394 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
imp 1102 1109
imp 1110 89
imp 1111 426
imp 1112 89
imp 1113 89
imp 403 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 456
imp 1123 89
imp 1124 89
imp 309 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 991 1133
all 1134
imp 1135 89
imp 1095 1136
imp 1137 89
imp 1138 89
imp 345 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
= 213 59
imp 1148 89
imp 1147 1149
imp 1150 89
imp 1151 89
imp 1083 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
* 405 5
s 1161
= 212 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 127
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
v n11
= 7 1176
imp 1177 89
all 1178
imp 1179 89
* 214 998
s 1181
= 160 1182
imp 1183 89
all 1184
imp 1185 89
v n22
* 1 1182
+ 1188 17
= 1187 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1186 1194
imp 1195 89
* 405 998
s 1197
= 7 1198
imp 1199 89
all 1200
imp 1201 89
* 1 1198
+ 1203 5
= 1187 1204
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1211 426
imp 1212 89
imp 1213 89
imp 1196 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 456
imp 1223 89
imp 1224 89
imp 309 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 386 1233
all 1234
imp 1235 89
imp 381 1236
imp 1237 89
imp 1238 89
imp 345 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 456
imp 1248 89
imp 1249 89
imp 309 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
imp 1180 1258
all 1259
imp 1260 89
imp 1175 1261
imp 1262 89
imp 1263 89
imp 345 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
= 346 1162
imp 1273 89
all 1274
imp 1275 89
+ 1167 112
= 17 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1276 1282
imp 1283 89
* 214 394
s 1285
= 160 1286
imp 1287 89
all 1288
imp 1289 89
v n17
* 1 1286
+ 1292 17
= 1291 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1290 1298
imp 1299 89
s 387
* 1301 394
s 1302
= 7 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 5
= 1291 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
imp 1316 426
imp 1317 89
imp 1318 89
imp 1300 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 456
imp 1328 89
imp 1329 89
imp 309 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1180 1338
all 1339
imp 1340 89
imp 1284 1341
imp 1342 89
imp 1343 89
imp 345 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
= 382 59
imp 1353 89
imp 1352 1354
imp 1355 89
imp 1356 89
imp 1272 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
+ 214 1
= 1366 974
imp 1367 89
all 1368
imp 1369 89
+ 979 213
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1370 1376
imp 1377 89
imp 1378 1072
imp 1379 89
imp 1380 89
imp 345 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
= 213 70
imp 1390 89
imp 1147 1391
imp 1392 89
imp 1393 89
imp 1389 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
spec 1363 5 506
spec 1397 1 506
= 213 338
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 336 1406
imp 1407 89
= 213 626
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 625 1413
imp 1414 89
= 524 302
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 300 1420
imp 1421 89
= 524 448
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 446 1427
imp 1428 89
imp 1429 89
imp 596 1430
imp 1431 89
imp 1432 89
imp 1422 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 528 1441
all 1442
imp 1443 89
imp 1415 1444
imp 1445 89
imp 1446 89
imp 1408 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
spec 827 112 506
* 51 112
s 1454
= 330 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 51
= 127 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
= 7 507
imp 1469 89
all 1470
imp 1471 89
* 234 382
s 1473
= 160 1474
imp 1475 89
all 1476
imp 1477 89
* 1 1474
+ 1479 17
= 507 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
imp 1478 1485
imp 1486 89
* 214 1291
s 1488
= 160 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 17
= 529 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
* 405 1291
s 1503
= 7 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 5
= 529 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
imp 1517 426
imp 1518 89
imp 1519 89
imp 1502 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 456
imp 1529 89
imp 1530 89
imp 309 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 386 1539
all 1540
imp 1541 89
imp 381 1542
imp 1543 89
imp 1544 89
imp 345 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
* 440 382
s 1554
= 439 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 69
= 507 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
imp 1568 89
imp 1553 1569
imp 1570 89
imp 1571 89
imp 1487 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1472 1580
all 1581
imp 1582 89
imp 937 1583
imp 1584 89
imp 1585 89
imp 1468 1586
imp 1587 89
spec 1450 17 506
mp 1468 506 506
mp 937 506 506
= 7 508
imp 1592 89
all 1593
imp 1594 89
= 7 717
imp 1596 89
all 1597
imp 1598 89
* 234 507
s 1600
= 160 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 17
= 524 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
* 440 507
s 1615
= 439 1616
imp 1617 89
all 1618
imp 1619 89
* 1 1616
+ 1621 69
= 524 1622
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1620 1627
imp 1628 89
imp 1629 89
imp 596 1630
imp 1631 89
imp 1632 89
imp 1614 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1599 1641
spec 1642 1 506
+ 507 1
= 1644 508
imp 1645 89
all 1646
imp 1647 89
= 160 524
imp 1649 89
all 1650
imp 1651 89
+ 524 1
= 1653 5
imp 1654 89
all 1655
imp 1656 89
imp 1657 195
imp 1652 1658
= 346 17
imp 1660 89
all 1661
imp 1662 89
= 346 5
imp 1664 89
all 1665
imp 1666 89
imp 108 1667
imp 1663 1668
all 1669
spec 125 176 506
spec 1670 382 1671
spec 1659 922 1672
mp 1472 1673 506
spec 102 382 506
mp 1648 1674 1675
mp 1595 1643 1676
intro 1677
gen 1678
mp 1582 1591 1679
intro 1680
mp 1585 1590 1681
intro 1682
mp 1588 1589 1683
intro 1684
mp 1452 1453 1685
intro 1686
mp 829 506 1687
mp 908 506 506
= 1366 940
imp 1690 89
all 1691
imp 1692 89
+ 945 213
= 127 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
+ 922 1
s 508
* 1703 127
s 1704
= 1702 1705
imp 1706 89
all 1707
imp 1708 89
* 1 1705
+ 1710 382
= 213 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1709 1716
imp 1717 89
= 7 1705
imp 1719 89
all 1720
imp 1721 89
+ 1710 5
= 213 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
= 213 1
imp 1730 1731
imp 1718 1732
s 717
* 1734 213
s 1735
= 160 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 17
= 382 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
= 7 1736
imp 1750 89
all 1751
imp 1752 89
+ 1741 5
= 382 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1761 104
imp 1749 1762
all 1763
= 7 1474
imp 1765 89
all 1766
imp 1767 89
+ 1479 5
= 507 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
imp 1776 104
imp 1487 1777
all 1778
all 1779
= 524 314
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 313 1785
imp 1786 89
imp 1787 104
imp 1422 1788
all 1789
all 1790
all 1791
spec 327 112 506
spec 1792 17 1793
spec 1780 214 1794
spec 1764 127 1795
spec 1733 59 1796
mp 1701 1797 506
mp 953 1798 506
mp 909 1689 1799
intro 1800
mp 912 1688 1801
intro 1802
mp 915 1401 1803
intro 1804
mp 1399 1400 1805
intro 1806
intro 1807
mp 953 506 506
intro 1809
intro 1810
mp 955 506 1811
intro 1812
dne 1813
mp 953 1808 1814
intro 1815
intro 1689
intro 1817
mp 955 506 1818
intro 1819
dne 1820
mp 908 1816 1821
intro 1822
mp 956 506 506
intro 1824
intro 1825
mp 958 506 1826
intro 1827
dne 1828
mp 956 1823 1829
intro 1830
intro 1591
intro 1832
mp 958 506 1833
intro 1834
dne 1835
mp 937 1831 1836
intro 1837
mp 959 1838 506
mp 1365 506 1839
intro 1840
gen 1841
mp 961 506 1842
intro 1843
dne 1844
mp 1160 506 1845
intro 1846
gen 1847
mp 964 971 1848
intro 1849
dne 1850
intro 1851
mp 494 506 506
intro 1853
intro 1854
mp 496 506 1855
intro 1856
dne 1857
mp 494 1852 1858
intro 1859
mp 362 506 506
intro 1861
intro 1862
mp 496 506 1863
intro 1864
dne 1865
mp 362 1860 1866
intro 1867
mp 497 506 506
intro 1869
intro 1870
mp 499 506 1871
intro 1872
dne 1873
mp 497 1868 1874
intro 1875
mp 345 506 506
intro 1877
intro 1878
mp 499 506 1879
intro 1880
dne 1881
mp 345 1876 1882
intro 1883
mp 500 1884 506
mp 921 506 1885
intro 1886
gen 1887
mp 502 506 1888
intro 1889
dne 1890
mp 716 506 1891
intro 1892
gen 1893
mp 505 506 1894
intro 1895
dne 1896
intro 1897
gen 1898
gen 1899
gen 1900
gen 1901
intro 1902
* 296 1
+ 1904 5
= 1905 213
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 313 1910
imp 1911 89
+ 1904 17
= 1913 213
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
imp 300 1918
imp 1919 89
* 211 213
s 1921
= 346 1922
imp 1923 89
all 1924
imp 1925 89
* 1922 1
+ 1927 112
= 1928 382
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
= 7 1922
imp 1936 89
all 1937
imp 1938 89
+ 1927 5
= 1940 382
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
= 17 1
imp 1947 1948
imp 1935 1949
* 214 382
s 1951
= 160 1952
imp 1953 89
all 1954
imp 1955 89
* 1952 1
+ 1957 17
= 1958 507
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
imp 1956 1963
imp 1964 89
= 7 1952
imp 1966 89
all 1967
imp 1968 89
+ 1957 5
= 1970 507
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 104
imp 1965 1978
all 1979
= 240 524
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
imp 238 1985
imp 1986 89
= 252 524
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 251 1992
imp 1993 89
imp 1994 104
imp 1987 1995
all 1996
all 1997
spec 264 127 506
spec 1998 266 1999
spec 1980 5 2000
spec 1950 1 2001
* 1 1922
+ 2003 5
= 382 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 1939 2009
imp 2010 89
imp 2011 1947
* 159 382
s 2013
= 7 2014
imp 2015 89
all 2016
imp 2017 89
* 1 2014
+ 2019 5
= 507 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2018 2025
imp 2026 89
* 2014 1
+ 2028 5
= 2029 507
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2018 2034
imp 2035 89
imp 2027 2036
all 2037
= 524 273
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 271 2043
imp 2044 89
= 282 524
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 271 2050
imp 2051 89
imp 2045 2052
all 2053
all 2054
spec 293 127 506
spec 2055 112 2056
spec 2038 17 2057
spec 2012 5 2058
mp 309 2059 506
mp 1920 2002 2060
spec 2012 1 2058
mp 321 2062 506
mp 1912 2061 2063
intro 2064
intro 2065
gen 2066
gen 2067
gen 2068
gen 2069
gen 2070
mp 328 1903 2071
intro 2072
mp 271 506 506
intro 2074
intro 2075
mp 279 506 2076
intro 2077
dne 2078
mp 271 506 2079
mp 277 506 506
intro 2081
intro 2082
mp 279 506 2083
intro 2084
dne 2085
spec 1915 1 506
* 296 5
+ 2088 17
= 2089 1
= 1 213
refl 127
law 2092
subst 2091 127 273 506 2093
= 2089 42
= 1904 301
spec 66 267 506
spec 2096 1 2097
refl 282
law 2099
subst 2095 281 272 2098 2100
subst 2090 273 127 2094 2101
mp 283 2087 2102
intro 2103
mp 1917 506 2104
intro 2105
gen 2106
mp 276 2086 2107
intro 2108
dne 2109
mp 286 2080 2110
intro 2111
intro 2112
gen 2113
gen 2114
gen 2115
gen 2116
mp 294 2073 2117
intro 2118
imp 224 89
all 2120
= 112 17
+ 219 17
= 220 2123
+ 1 127
+ 1 112
= 2125 2126
= 127 112
imp 2127 2128
+ 1 213
= 2130 13
= 213 5
imp 2131 2132
all 2133
spec 46 112 506
spec 2134 17 2135
spec 2129 219 2136
* 214 17
+ 2138 127
= 2139 1
= 382 1
* 214 1
+ 2142 112
+ 2138 112
= 2143 2144
= 1 5
= 1 17
= 8 112
imp 2148 89
all 2149
imp 2150 89
imp 2151 1948
imp 121 2152
spec 202 5 506
spec 2153 1 2154
= 346 214
imp 2156 89
all 2157
imp 2158 89
= 212 922
imp 2160 89
all 2161
imp 2162 89
+ 367 112
= 2164 382
+ 2142 127
= 2166 382
imp 2167 187
imp 2165 2168
imp 2163 2169
= 1366 508
imp 2171 89
all 2172
imp 2173 89
* 922 5
+ 2175 127
= 2176 507
* 922 1
+ 2178 213
= 2179 507
imp 2180 187
imp 2177 2181
imp 2174 2182
all 2183
= 1702 717
imp 2185 89
all 2186
imp 2187 89
+ 509 213
= 2189 524
* 508 1
+ 2191 17
= 2192 524
imp 2193 187
imp 2190 2194
imp 2188 2195
all 2196
all 2197
= 212 972
imp 2199 89
all 2200
imp 2201 89
+ 718 112
= 2203 733
* 717 1
+ 2205 17
= 2206 733
imp 2207 187
imp 2204 2208
imp 2202 2209
all 2210
all 2211
all 2212
= 220 404
= 223 404
imp 2215 187
imp 2214 2216
imp 218 2217
all 2218
all 2219
all 2220
all 2221
spec 232 213 506
spec 2222 127 2223
spec 2213 17 2224
spec 2198 112 2225
spec 2184 1 2226
spec 2170 5 2227
mp 2159 2228 506
mp 224 2229 506
mp 221 2230 506
mp 108 2155 2231
= 1366 922
imp 2233 89
all 2234
imp 2235 89
= 2139 382
= 2143 382
imp 2238 2151
imp 2237 2239
imp 2236 2240
= 1702 508
imp 2242 89
all 2243
imp 2244 89
+ 2175 213
= 2246 507
+ 2178 127
= 2248 507
imp 2249 187
imp 2247 2250
imp 2245 2251
all 2252
+ 508 1
= 2254 717
imp 2255 89
all 2256
imp 2257 89
+ 509 382
= 2259 524
imp 2260 2194
imp 2258 2261
all 2262
all 2263
spec 2213 112 2224
spec 2264 17 2265
spec 2253 5 2266
spec 2241 1 2267
mp 218 2268 506
mp 221 2269 506
mp 224 2270 506
mp 187 2232 2271
refl 5
law 2273
subst 2147 5 1 2272 2274
refl 1
law 2276
subst 2146 1 5 2275 2277
refl 2123
law 2279
subst 2145 5 1 2278 2280
= 1 2164
refl 223
law 2283
subst 2282 223 213 506 2284
subst 2141 223 2123 2281 2285
subst 2140 213 2123 2286 506
mp 2124 2137 2287
mp 2122 506 2288
intro 2289
gen 2290
mp 2121 506 2291
intro 2292
dne 2293
mp 37 506 2294
intro 2295
gen 2296
mp 243 506 2297
intro 2298
dne 2299
intro 2300
mp 256 506 506
intro 2302
intro 2303
mp 258 506 2304
intro 2305
dne 2306
mp 256 2301 2307
intro 2308
mp 251 506 506
intro 2310
intro 2311
mp 258 506 2312
intro 2313
dne 2314
mp 251 2309 2315
intro 2316
mp 259 2317 506
intro 2318
mp 244 506 506
intro 2320
intro 2321
mp 246 506 2322
intro 2323
dne 2324
mp 244 2319 2325
intro 2326
mp 238 506 506
intro 2328
intro 2329
mp 246 506 2330
intro 2331
dne 2332
mp 238 2327 2333
intro 2334
mp 247 2335 506
intro 2336
intro 2337
gen 2338
gen 2339
gen 2340
gen 2341
mp 265 2119 2342
intro 2343
s 2139
+ 2345 1
= 2346 2139
imp 2347 89
all 2348
imp 2349 89
spec 172 220 506
+ 2164 1
= 2352 2139
imp 2353 89
all 2354
imp 2355 89
= 2346 2164
imp 2357 89
all 2358
imp 2359 89
+ 923 213
s 2361
+ 2362 1
* 922 17
+ 2364 127
= 2363 2365
imp 2366 89
all 2367
imp 2368 89
+ 2365 1
= 2370 5
imp 2371 89
all 2372
imp 2373 89
= 2363 5
imp 2375 89
all 2376
imp 2377 89
imp 2374 2378
imp 2369 2379
* 508 127
+ 2381 382
s 2382
+ 2383 1
= 2384 17
imp 2385 89
all 2386
imp 2387 89
= 2384 5
imp 2389 89
all 2390
imp 2391 89
imp 108 2392
imp 2388 2393
all 2394
s 220
spec 125 2396 506
spec 2395 223 2397
spec 2380 220 2398
+ 2138 214
+ 2400 1
= 2401 2164
imp 2402 89
all 2403
imp 2404 89
= 2346 2400
imp 2406 89
all 2407
imp 2408 89
+ 923 922
= 2363 2410
imp 2411 89
all 2412
imp 2413 89
+ 2410 1
= 2415 5
imp 2416 89
all 2417
imp 2418 89
imp 2419 2378
imp 2414 2420
+ 219 211
spec 2395 2422 2397
spec 2421 223 2423
+ 2138 211
+ 2425 1
= 2426 2400
imp 2427 89
all 2428
imp 2429 89
= 2346 2425
imp 2431 89
all 2432
imp 2433 89
+ 923 214
= 2363 2435
imp 2436 89
all 2437
imp 2438 89
+ 2435 1
= 2440 5
imp 2441 89
all 2442
imp 2443 89
imp 2444 2378
imp 2439 2445
+ 219 234
spec 2395 2447 2397
spec 2446 2422 2448
= 2396 2447
= 2345 1
imp 2451 2378
spec 110 2396 506
spec 2452 2447 2453
= 1 2425
addS 219 112
law 2456
refl 2447
law 2458
subst 2455 2447 2396 2457 2459
mp 2450 2454 2460
mp 2434 2449 2461
+ 2138 1
= 2463 2138
imp 2464 89
all 2465
imp 2466 89
+ 923 1
= 2468 923
imp 2469 89
all 2470
imp 2471 89
= 1366 5
imp 2473 89
all 2474
imp 2475 89
+ 923 5
= 2440 2477
imp 2478 89
all 2479
imp 2480 89
imp 2476 2481
imp 2472 2482
+ 2381 1
= 2484 2381
imp 2485 89
all 2486
imp 2487 89
+ 2381 17
+ 2489 1
+ 2381 5
= 2490 2491
imp 2492 89
all 2493
imp 2494 89
imp 108 2495
imp 2488 2496
all 2497
* 717 213
+ 2499 1
= 2500 112
imp 2501 89
all 2502
imp 2503 89
+ 2499 17
+ 2505 1
= 2506 135
imp 2507 89
all 2508
imp 2509 89
imp 108 2510
imp 2504 2511
all 2512
all 2513
spec 144 219 506
spec 2514 219 2515
spec 2498 234 2516
spec 2483 211 2517
spec 92 219 506
mp 2467 2518 2519
mp 218 2520 506
mp 2430 2462 2521
mp 2409 2424 2522
+ 367 1
= 2524 2164
imp 2525 89
all 2526
imp 2527 89
= 2401 367
imp 2529 89
all 2530
imp 2531 89
= 2415 2364
imp 2533 89
all 2534
imp 2535 89
+ 2364 1
= 2537 5
imp 2538 89
all 2539
imp 2540 89
imp 2541 2419
imp 2536 2542
+ 2381 508
+ 2544 1
= 2545 17
imp 2546 89
all 2547
imp 2548 89
= 2545 5
imp 2550 89
all 2551
imp 2552 89
imp 108 2553
imp 2549 2554
all 2555
spec 125 2422 506
spec 2556 222 2557
spec 2543 223 2558
* 214 159
+ 2560 1
= 2561 367
imp 2562 89
all 2563
imp 2564 89
= 2401 2560
imp 2566 89
all 2567
imp 2568 89
* 922 234
= 2415 2570
imp 2571 89
all 2572
imp 2573 89
+ 2570 1
= 2575 5
imp 2576 89
all 2577
imp 2578 89
imp 2579 2419
imp 2574 2580
* 211 6
spec 2556 2582 2557
spec 2581 222 2583
= 2422 2582
= 2400 1
imp 2586 2419
spec 110 2422 506
spec 2587 2582 2588
= 1 2560
mulS 211 5
law 2591
refl 2582
law 2593
subst 2590 2582 2422 2592 2594
mp 2585 2589 2595
mp 2569 2584 2596
= 1366 214
imp 2598 89
all 2599
imp 2600 89
= 1702 922
imp 2602 89
all 2603
imp 2604 89
= 2575 2175
imp 2606 89
all 2607
imp 2608 89
imp 1667 2609
imp 2605 2610
= 2254 508
imp 2612 89
all 2613
imp 2614 89
* 508 17
+ 2616 1
= 2617 509
imp 2618 89
all 2619
imp 2620 89
imp 108 2621
imp 2615 2622
all 2623
+ 717 1
= 2625 112
imp 2626 89
all 2627
imp 2628 89
* 717 17
+ 2630 1
= 2631 148
imp 2632 89
all 2633
imp 2634 89
imp 108 2635
imp 2629 2636
all 2637
all 2638
spec 157 211 506
spec 2639 211 2640
spec 2624 6 2641
spec 2611 1 2642
spec 92 211 506
mp 2601 2643 2644
mp 195 2645 506
mp 2565 2597 2646
mp 2532 2559 2647
= 223 223
spec 2526 17 506
mp 2649 2650 2284
intro 2651
mp 2528 2648 2652
mp 2405 2523 2653
mp 2360 2399 2654
= 223 220
= 2164 1
imp 2657 2374
spec 110 223 506
spec 2658 220 2659
= 1 2139
refl 220
law 2662
subst 2661 220 213 506 2663
subst 2657 213 220 2664 506
mp 2656 2660 2665
mp 2356 2655 2666
mp 2350 2351 2667
intro 2668
imp 187 89
spec 209 1 506
spec 208 5 2671
mp 2670 2672 506
mp 195 2669 2673
intro 2674
dne 2675
intro 2676
intro 2677
intro 2678
gen 2679
gen 2680
gen 2681
gen 2682
gen 2683
gen 2684
mp 233 2344 2685
intro 2686
imp 2146 89
spec 198 1 506
spec 197 5 2689
imp 121 89
imp 2691 2151
spec 189 5 506
spec 2692 1 2693
mp 183 2694 506
mp 187 2690 2695
imp 1948 121
spec 110 5 506
spec 2697 1 2698
subst 2146 1 5 506 2277
mp 104 2699 2700
mp 108 506 2701
intro 2702
mp 2688 2696 2703
intro 2704
gen 2705
gen 2706
mp 210 2687 2707
intro 2708
= 160 17
imp 2710 89
all 2711
imp 2712 89
spec 172 5 506
= 212 17
imp 2715 89
all 2716
imp 2717 89
= 212 5
imp 2719 89
all 2720
imp 2721 89
imp 108 2722
imp 2718 2723
all 2724
spec 125 6 506
spec 2725 1 2726
spec 1669 5 2727
imp 1948 89
imp 2729 1667
imp 121 2730
spec 198 5 506
spec 2731 1 2732
mp 108 2733 506
mp 191 2734 506
mp 195 2728 2735
mp 187 2736 506
mp 2713 2714 2737
intro 2738
dne 2739
intro 2740
intro 2741
gen 2742
gen 2743
mp 203 2709 2744
intro 2745
spec 181 1 506
mp 175 2747 506
= 212 112
imp 2749 89
all 2750
imp 2751 89
spec 2750 1 506
+ 211 5
= 2754 1
= 1 112
= 1 133
refl 135
law 2758
subst 2757 135 17 506 2759
refl 17
law 2761
subst 2756 17 135 2760 2762
= 2754 128
subst 2147 5 176 506 2274
+ 51 2126
+ 112 176
+ 127 6
= 1 2768
= 2768 1
+ 51 1
+ 112 2771
+ 51 5
+ 127 2773
= 2774 1
+ 51 113
+ 127 5
+ 51 2777
= 2778 2771
= 128 2125
spec 15 112 506
spec 2780 1 2781
refl 2776
law 2783
subst 2779 113 2126 2782 2784
+ 127 2771
+ 51 128
= 2786 2787
+ 213 8
+ 213 1
+ 5 2790
= 2789 2791
all 2792
spec 34 112 506
spec 2793 51 2794
spec 2788 1 2795
subst 2775 2776 2766 2785 2796
= 2768 128
= 6 1
+ 1 51
spec 15 1 506
spec 14 51 2801
+ 5 51
= 1 2803
= 2803 1
+ 1 0
s 2806
+ 5 0
s 2808
= 2809 176
add0 1
law 2811
refl 2807
law 2813
subst 2810 2806 1 2812 2814
addS 1 0
law 2816
subst 2805 2807 176 2815 2817
refl 2800
law 2819
subst 2804 2800 176 2818 2820
subst 2799 2800 2771 2802 2821
refl 2767
law 2823
subst 2798 176 2771 2822 2824
subst 2770 2772 2766 2797 2825
subst 2769 2767 2766 2826 2824
+ 51 112
+ 2828 1
+ 51 127
+ 2830 5
= 2831 1
+ 2830 1
= 2833 2787
+ 2773 1
+ 51 8
= 2835 2836
all 2837
spec 23 51 506
spec 2838 112 2839
spec 2834 1 2840
subst 2832 2776 2766 2785 2841
= 2754 13
= 211 1
+ 112 51
spec 2780 51 2781
+ 127 51
= 1 2847
= 2847 1
+ 112 0
s 2850
+ 127 0
s 2852
= 2853 176
add0 112
law 2855
refl 2851
law 2857
subst 2854 2850 112 2856 2858
addS 112 0
law 2860
subst 2849 2851 234 2859 2861
refl 2845
law 2863
subst 2848 2845 234 2862 2864
subst 2844 2845 2828 2846 2865
refl 346
law 2867
subst 2843 234 2828 2866 2868
subst 2755 2829 2766 2842 2869
subst 2755 2766 2767 2827 2870
subst 2764 176 5 2765 2871
subst 2755 135 17 2763 2872
mp 1660 2753 2873
intro 2874
mp 2752 506 2875
intro 2876
gen 2877
mp 179 2748 2878
intro 2879
dne 2880
mp 1663 506 2881
intro 2882
= 112 1
= 112 113
subst 2146 1 0 506 2277
= 1 2850
+ 17 0
add0 17
law 2889
refl 2888
law 2891
subst 2887 2888 17 2890 2892
subst 2885 0 1 2886 2893
subst 2884 25 5 506 2894
mp 37 506 2895
intro 2896
dne 2897
mp 1663 506 2898
intro 2899
mp 175 2883 2900
intro 2901
dne 2902
mp 1663 506 2903
intro 2904
gen 2905
mp 107 506 2906
intro 2907
dne 2908
intro 2909
intro 2910
gen 2911
gen 2912
mp 199 2746 2913
intro 2914
imp 195 89
= 8 159
imp 2917 89
all 2918
imp 2919 89
imp 2916 2920
all 2921
imp 189 2922
all 2923
imp 97 89
= 8 0
imp 2926 89
all 2927
imp 2928 89
imp 2925 2929
all 2930
ind 189
spec 97 1 506
mp 97 506 2933
intro 2934
dne 2935
intro 2936
gen 2937
mp 2931 2932 2938
= 25 234
imp 2940 89
all 2941
imp 2942 89
= 8 211
imp 2944 89
all 2945
imp 2946 89
spec 166 1 506
spec 165 17 2948
= 128 5
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
= 8 127
imp 2955 89
all 2956
imp 2957 89
imp 2954 2958
spec 2959 1 506
= 212 6
imp 2961 89
all 2962
imp 2963 89
imp 2953 2964
spec 166 17 506
spec 2965 1 2966
mp 121 2967 506
subst 2722 176 5 2765 2968
mp 1663 506 2969
intro 2970
mp 2691 2960 2971
mp 2151 2949 2972
subst 2947 176 5 2765 2973
mp 2943 506 2974
intro 2975
gen 2976
mp 179 2748 2977
intro 2978
dne 2979
mp 2920 506 2980
intro 2981
= 8 234
imp 2983 89
all 2984
imp 2985 89
spec 97 6 506
subst 2986 0 1 2886 2987
mp 2920 506 2988
intro 2989
mp 175 2982 2990
intro 2991
dne 2992
intro 2993
gen 2994
intro 2995
gen 2996
mp 2924 2939 2997
mp 190 2915 2998
intro 2999
= 176 0
imp 3001 89
= 6 176
imp 3003 89
all 3004
imp 3005 89
imp 3002 3006
imp 181 3007
all 3008
= 0 0
imp 3010 89
= 0 176
imp 3012 89
all 3013
imp 3014 89
imp 3011 3015
ind 181
refl 0
law 3018
mp 3010 506 3019
intro 3020
dne 3021
intro 3022
mp 3016 3017 3023
= 176 176
spec 3004 1 506
refl 176
law 3027
mp 3025 3026 3028
intro 3029
intro 3030
intro 3031
gen 3032
mp 3009 3024 3033
mp 182 3000 3034
intro 3035
nz 1
law 3037
+ 5 176
= 3039 2808
+ 1 6
= 3041 2806
= 6 0
imp 3042 3043
+ 1 159
= 3045 13
= 159 5
imp 3046 3047
all 3048
spec 46 176 506
spec 3049 0 3050
spec 3044 5 3051
+ 17 6
= 3053 1
+ 159 5
= 3055 1
= 1 2888
add0 5
law 3058
refl 2808
law 3060
subst 3057 2808 5 3059 3061
subst 3056 5 2808 3062 506
+ 51 13
= 1 3055
+ 51 17
+ 3066 5
= 3067 1
+ 51 18
= 3069 2771
= 25 42
spec 15 5 506
spec 3071 1 3072
refl 2836
law 3074
subst 3070 8 13 3073 3075
+ 3066 1
+ 51 25
= 3077 3078
spec 2838 5 2839
spec 3079 1 3080
subst 3068 2836 3064 3076 3081
= 3055 13
= 159 1
spec 3071 51 3072
+ 17 51
= 1 3086
= 3086 1
s 2888
= 3089 176
refl 2809
law 3091
subst 3090 2808 5 3059 3092
addS 5 0
law 3094
subst 3088 2809 6 3093 3095
refl 2803
law 3097
subst 3087 2803 6 3096 3098
subst 3084 2803 2773 3085 3099
refl 7
law 3101
subst 3083 6 2773 3100 3102
subst 3056 2835 3064 3082 3103
subst 3065 7 3064 3104 3102
+ 5 2771
+ 17 2773
= 3107 1
+ 17 2771
= 3109 3078
+ 112 8
+ 5 113
= 3111 3112
all 3113
spec 34 5 506
spec 3114 51 3115
spec 3110 1 3116
subst 3108 2836 3064 3076 3117
= 3053 25
refl 3039
law 3120
subst 3119 176 2771 2822 3121
subst 3054 3106 3064 3118 3122
subst 3054 3064 7 3105 3123
subst 3054 7 2808 3063 3124
mp 3040 3052 3125
mp 3001 3038 3126
mp 89 506 3127
intro 3128
gen 3129
mp 170 506 3130
intro 3131
dne 3132
intro 3133
gen 3134
mp 173 3036 3135
intro 3136
= 346 159
imp 3138 89
all 3139
imp 3140 89
spec 3139 1 506
+ 234 5
= 3143 176
= 1 135
refl 25
law 3146
subst 3145 25 5 506 3147
subst 2147 5 25 3148 2274
= 3143 1
+ 51 42
s 25
s 135
= 1 3153
= 3153 1
+ 42 51
+ 5 112
+ 3157 51
= 3158 1
+ 1 3066
= 3106 2836
spec 34 1 506
spec 33 51 3162
spec 3161 17 3163
+ 1 3086
+ 5 2845
= 3166 8
= 113 2126
spec 15 17 506
spec 3168 51 3169
refl 3165
law 3171
subst 3167 3086 3066 3170 3172
+ 3157 1
= 3174 3112
spec 23 1 506
spec 22 17 3176
spec 3175 51 3177
subst 3159 3165 3160 3173 3178
subst 3159 3160 3151 3164 3179
s 42
= 1 3158
+ 42 0
s 3183
+ 3157 0
s 3185
= 3186 176
add0 42
law 3188
refl 3184
law 3190
subst 3187 3183 42 3189 3191
addS 42 0
law 3193
subst 3159 3184 3181 3192 3194
refl 3156
law 3196
subst 3182 3156 3181 3195 3197
= 3153 176
spec 3168 1 3169
refl 3152
law 3201
subst 3199 25 42 3200 3202
subst 3155 3181 3156 3198 3203
subst 3155 3156 3151 3180 3204
subst 3154 3152 3151 3205 3202
+ 2828 5
= 3207 1
+ 51 135
= 3209 2771
refl 3078
law 3211
subst 3210 25 42 3200 3212
= 2829 2776
spec 2838 17 2839
spec 3214 1 3215
subst 3208 3078 3151 3213 3216
= 3143 13
= 234 1
= 1 2845
= 2845 1
= 2851 176
refl 3089
law 3223
subst 3222 2888 17 2890 3224
addS 17 0
law 3226
subst 3221 3089 159 3225 3227
refl 3086
law 3229
subst 3220 3086 159 3228 3230
subst 3219 3086 3066 3170 3231
refl 160
law 3233
subst 3218 159 3066 3232 3234
subst 3150 3077 3151 3217 3235
subst 3150 3151 3152 3206 3236
subst 3144 25 5 3149 3237
mp 161 3142 3238
intro 3239
mp 3141 506 3240
intro 3241
gen 3242
mp 107 506 3243
intro 3244
dne 3245
intro 3246
gen 3247
gen 3248
mp 167 3137 3249
intro 3250
* 213 112
+ 3252 1
= 3253 146
imp 3254 89
all 3255
imp 3256 89
* 382 127
+ 3258 1
= 3259 3252
imp 3260 89
all 3261
imp 3262 89
* 5 112
* 127 1
+ 3264 3265
+ 3252 3266
= 3267 146
spec 3261 3266 506
* 17 127
+ 3270 64
+ 3258 3271
* 1 112
= 3272 3273
+ 213 5
+ 382 17
= 1 3276
refl 3275
law 3278
subst 3277 3275 127 506 3279
subst 2091 127 3275 3280 2093
* 3276 5
+ 3270 3282
+ 3258 3283
* 3276 1
= 3284 3285
= 1 2777
refl 113
law 3288
subst 3287 113 17 506 3289
subst 2756 17 113 3290 2762
= 3284 1
* 1 213
* 112 213
+ 3264 3294
+ 3293 3295
+ 64 3296
* 3275 113
* 3276 2777
= 1 3299
= 3299 1
+ 5 213
* 3302 2126
+ 17 382
+ 5 127
* 3304 3305
= 3306 1
+ 64 3264
+ 3293 3294
+ 3308 3309
* 5 17
+ 3311 3270
* 5 382
* 127 382
+ 3313 3314
+ 3312 3315
= 3316 1
+ 3264 3309
+ 64 3318
+ 3270 3315
+ 3311 3320
+ 3311 1
= 3321 3322
+ 3313 1
+ 3270 3324
+ 3270 1
+ 3313 3326
= 3325 3327
+ 3294 8
+ 3294 1
+ 5 3330
= 3329 3331
all 3332
spec 34 3264 506
spec 3333 3293 3334
spec 3328 3294 3335
refl 3319
law 3337
subst 3323 3318 3296 3336 3338
+ 3312 1
+ 3311 3326
= 3340 3341
* 17 112
+ 3343 5
+ 3344 1
+ 3343 8
= 3345 3346
all 3347
spec 23 64 506
spec 3348 3264 3349
spec 3342 3309 3350
subst 3317 3319 3297 3339 3351
* 5 2126
* 213 2126
+ 3353 3354
* 17 3305
* 382 3305
+ 3356 3357
= 3358 1
+ 3308 3354
+ 3312 3357
= 3361 3340
= 3357 1
* 213 1
+ 3364 3252
* 382 5
+ 3366 3258
= 3367 1
+ 3293 3252
+ 3313 3258
= 3370 3324
* 382 1
* 1 382
= 3372 3373
spec 66 213 506
spec 3374 112 3375
refl 3369
law 3377
subst 3371 3252 3294 3376 3378
+ 1 3258
= 3367 3380
spec 3374 1 3375
refl 3365
law 3383
subst 3381 3364 3293 3382 3384
subst 3368 3369 3309 3379 3385
* 382 8
+ 3366 3372
= 3387 3388
* 507 8
* 507 5
* 507 1
+ 3391 3392
= 3390 3393
all 3394
spec 74 213 506
spec 3395 1 3396
spec 3389 112 3397
subst 3363 3365 3309 3386 3398
refl 3360
law 3400
subst 3362 3354 3309 3399 3401
+ 1 3357
= 3358 3403
= 3356 1
+ 59 3264
+ 69 3270
+ 1 3270
= 3407 3408
* 1 17
= 70 3410
spec 66 5 506
spec 3411 1 3412
refl 3406
law 3414
subst 3409 59 64 3413 3415
* 112 8
* 112 1
+ 148 3418
= 3417 3419
all 3420
spec 74 5 506
spec 3421 1 3422
spec 72 112 3423
subst 3405 3406 3308 3416 3424
refl 3355
law 3426
subst 3404 3353 3308 3425 3427
subst 3359 3360 3310 3402 3428
* 3304 1
+ 70 3372
= 3430 3431
* 135 1
+ 3418 59
= 3433 3434
all 3435
spec 80 5 506
spec 3436 213 3437
spec 3432 2126 3438
subst 3307 3355 3310 3429 3439
subst 3307 3310 3297 3352 3440
* 3302 113
* 3304 2777
= 3443 3430
refl 3442
law 3445
subst 3444 113 2126 2782 3446
* 1 2777
= 3299 3448
+ 382 1
+ 1 382
= 3450 3451
spec 15 213 506
spec 3452 5 3453
refl 3298
law 3455
subst 3449 3275 3302 3454 3456
subst 3301 3442 3303 3447 3457
subst 3301 3303 3297 3441 3458
subst 3300 3298 3297 3459 3456
+ 3293 3264
+ 64 3461
+ 3294 3462
+ 3313 3270
+ 3311 3464
+ 3314 3465
= 3466 1
+ 3294 3461
+ 64 3468
+ 3314 3464
+ 3311 3470
= 3471 3322
= 3470 1
+ 3294 3264
+ 3293 3474
+ 3314 3270
+ 3313 3476
= 3477 3324
+ 3314 1
+ 1 3314
= 3479 3480
spec 15 3294 506
spec 3481 3264 3482
refl 3475
law 3484
subst 3478 3474 3295 3483 3485
+ 3314 3324
+ 3313 3479
= 3487 3488
* 213 507
+ 3490 8
+ 3490 1
+ 5 3492
= 3491 3493
all 3494
spec 34 3294 506
spec 3495 3293 3496
spec 3489 3264 3497
subst 3473 3475 3296 3486 3498
refl 3469
law 3500
subst 3472 3468 3296 3499 3501
+ 3314 3322
+ 3311 3479
= 3503 3504
spec 3495 64 3496
spec 3505 3461 3506
subst 3467 3469 3297 3502 3507
* 3275 1
+ 3264 3509
+ 3294 3510
+ 3314 3283
= 3512 3479
= 3283 1
+ 64 3293
+ 3264 3515
+ 3311 3313
+ 3270 3517
= 3518 1
+ 3264 3293
+ 64 3520
+ 3270 3313
+ 3311 3522
= 3523 3322
= 3326 3408
spec 15 3264 506
spec 3525 3293 3526
refl 3521
law 3528
subst 3524 3520 3461 3527 3529
+ 3270 3322
= 3531 3341
spec 3333 64 3334
spec 3532 3293 3533
subst 3519 3521 3462 3530 3534
= 3283 3326
= 3282 1
* 3302 1
* 3304 5
= 3539 1
+ 59 3364
+ 69 3366
= 3542 1
+ 64 3364
+ 3311 3366
= 3545 3322
refl 3544
law 3547
subst 3546 3364 3293 3382 3548
+ 1 3366
= 3542 3550
refl 3541
law 3552
subst 3551 59 64 3413 3553
subst 3543 3544 3515 3549 3554
spec 3432 1 3438
subst 3540 3541 3515 3555 3556
= 3282 64
refl 3509
law 3559
subst 3558 3275 3302 3454 3560
subst 3537 3538 3515 3557 3561
refl 3510
law 3563
subst 3536 3509 3515 3562 3564
subst 3514 3516 3462 3535 3565
refl 3511
law 3567
subst 3513 3510 3462 3566 3568
+ 1 3283
= 3284 3570
+ 3252 3510
refl 3572
law 3573
subst 3571 3252 3294 3376 3574
subst 3292 3511 3463 3569 3575
subst 3292 3463 3297 3508 3576
subst 3292 3297 3298 3460 3577
subst 3286 113 17 3291 3578
subst 3274 3275 127 3281 3579
mp 3268 3269 3580
intro 3581
mp 3263 506 3582
intro 3583
gen 3584
mp 116 506 3585
intro 3586
dne 3587
mp 3257 506 3588
intro 3589
gen 3590
mp 131 506 3591
intro 3592
dne 3593
intro 3594
intro 3595
gen 3596
gen 3597
gen 3598
gen 3599
mp 158 3251 3600
intro 3601
+ 213 112
+ 3603 1
= 3604 133
imp 3605 89
all 3606
imp 3607 89
+ 382 127
+ 3609 1
= 3610 3603
imp 3611 89
all 3612
imp 3613 89
+ 3603 8
= 3615 133
spec 3612 8 506
+ 3609 18
= 3618 2126
+ 3276 1
= 3618 3620
= 3618 1
+ 112 213
+ 5 3623
+ 1 3624
+ 3275 113
+ 3276 2777
= 1 3627
= 3627 1
+ 3302 2126
+ 3304 3305
= 3631 1
+ 1 3623
+ 5 3633
spec 3114 1 3115
spec 32 3623 3635
+ 213 2126
+ 5 3637
+ 382 3305
+ 17 3639
= 3640 25
= 3639 1
+ 1 3603
+ 5 3609
= 3644 8
spec 3452 112 3453
refl 3643
law 3647
subst 3645 3603 3623 3646 3648
+ 382 8
+ 5 3450
= 3650 3651
+ 507 8
+ 5 1644
= 3653 3654
all 3655
spec 34 213 506
spec 3656 1 3657
spec 3652 112 3658
subst 3642 3643 3633 3649 3659
refl 3638
law 3661
subst 3641 3637 3633 3660 3662
+ 3304 1
+ 17 3450
= 3664 3665
+ 135 1
= 3667 3111
all 3668
spec 23 5 506
spec 3669 213 3670
spec 3666 2126 3671
subst 3632 3638 3634 3663 3672
subst 3632 3634 3625 3636 3673
+ 3302 113
+ 3304 2777
= 3676 3664
refl 3675
law 3678
subst 3677 113 2126 2782 3679
+ 1 2777
= 3627 3681
refl 3626
law 3683
subst 3682 3275 3302 3454 3684
subst 3629 3675 3630 3680 3685
subst 3629 3630 3625 3674 3686
subst 3628 3626 3625 3687 3684
+ 3623 13
+ 127 382
+ 3690 421
= 3691 1
+ 1 3302
+ 112 3693
+ 5 3304
+ 127 3695
= 3696 1
+ 112 3302
+ 1 3698
+ 127 3304
+ 5 3700
= 3701 8
+ 127 25
+ 17 128
= 3703 3704
spec 2793 5 2794
spec 3705 213 3706
refl 3699
law 3708
subst 3702 3698 3624 3707 3709
+ 127 8
+ 5 128
= 3711 3712
spec 2793 1 2794
spec 3713 3302 3714
subst 3697 3699 3625 3710 3715
+ 213 13
+ 112 3717
+ 382 421
+ 127 3719
= 3720 128
= 3719 1
+ 1 3275
+ 5 3276
= 3724 8
refl 3723
law 3726
subst 3725 3275 3302 3454 3727
spec 3652 5 3658
subst 3722 3723 3693 3728 3729
refl 3718
law 3731
subst 3721 3717 3693 3730 3732
+ 3690 1
+ 127 3450
= 3734 3735
+ 3275 1
= 3737 2789
all 3738
spec 23 112 506
spec 3739 213 3740
spec 3736 13 3741
subst 3692 3718 3694 3733 3742
subst 3692 3694 3625 3716 3743
+ 3623 8
+ 3690 18
= 3746 3734
refl 3745
law 3748
subst 3747 8 13 3073 3749
+ 1 18
= 3618 3751
refl 3615
law 3753
subst 3752 3603 3623 3646 3754
subst 3622 3745 3689 3750 3755
subst 3622 3689 3625 3744 3756
subst 3622 3625 3626 3688 3757
subst 3621 113 17 3291 3758
subst 3619 3275 127 3281 3759
mp 3616 3617 3760
intro 3761
mp 3614 506 3762
intro 3763
gen 3764
mp 116 506 3765
intro 3766
dne 3767
mp 3608 506 3768
intro 3769
gen 3770
mp 131 506 3771
intro 3772
dne 3773
intro 3774
intro 3775
gen 3776
gen 3777
gen 3778
gen 3779
mp 145 3602 3780
intro 3781
= 128 17
imp 3783 89
all 3784
imp 3785 89
= 2790 112
imp 3787 89
all 3788
imp 3789 89
= 3711 17
spec 3788 8 506
+ 213 18
= 3793 1
= 3793 13
= 1 127
+ 213 17
= 1 3797
refl 2777
law 3799
subst 3798 2777 112 506 3800
refl 112
law 3802
subst 3796 112 2777 3801 3803
+ 1 3305
+ 2777 1
+ 3797 5
= 1 3807
= 3807 1
+ 3305 1
+ 17 213
+ 3811 5
= 3812 1
+ 5 2125
spec 32 127 3635
+ 17 3275
= 3816 25
= 2790 2130
spec 15 127 506
spec 3818 1 3819
refl 3712
law 3821
subst 3817 128 2125 3820 3822
+ 3811 1
+ 17 2790
= 3824 3825
spec 3669 127 3670
spec 3826 1 3827
subst 3813 3712 3814 3823 3828
subst 3813 3814 3805 3815 3829
= 3807 13
spec 3818 5 3819
refl 3806
law 3833
subst 3831 2777 3305 3832 3834
subst 3809 3810 3805 3830 3835
subst 3808 3806 3805 3836 3834
+ 127 13
+ 213 421
= 3839 1
+ 5 3797
= 3841 8
refl 3681
law 3843
subst 3842 2777 3305 3832 3844
all 3652
spec 34 127 506
spec 3846 1 3847
spec 2792 5 3848
subst 3840 3681 3805 3845 3849
= 3793 2790
refl 3711
law 3852
subst 3851 8 13 3073 3853
subst 3794 3838 3805 3850 3854
subst 3794 3805 3806 3837 3855
subst 3795 2777 112 3804 3856
subst 3794 113 17 3291 3857
mp 3791 3792 3858
intro 3859
mp 3790 506 3860
intro 3861
gen 3862
mp 116 506 3863
intro 3864
dne 3865
mp 3786 506 3866
intro 3867
gen 3868
mp 116 506 3869
intro 3870
dne 3871
intro 3872
intro 3873
gen 3874
gen 3875
gen 3876
mp 126 3782 3877
intro 3878
= 2808 1
spec 106 0 506
= 2888 1
subst 3882 5 1 506 3059
mp 3880 3881 3883
intro 3884
intro 3885
gen 3886
gen 3887
mp 111 3879 3888
intro 3889
= 2800 176
spec 100 51 506
= 1 6
subst 3893 176 2771 2822 3028
subst 2805 2771 176 3894 2802
mp 3891 3892 3895
intro 3896
gen 3897
mp 103 3890 3898
intro 3899
spec 95 1 506
spec 3 1 506
mp 3 3901 3902
intro 3903
gen 3904
mp 98 3900 3905
intro 3906
= 2806 1
spec 90 0 506
mp 3908 3909 2812
intro 3910
gen 3911
mp 93 3907 3912
intro 3913
* 69 176
* 5 176
* 17 3916
= 3915 3917
imp 84 3918
all 3919
* 59 0
* 1 0
* 5 3922
= 3921 3923
ind 84
* 69 0
= 3926 1
= 0 1
* 5 0
* 17 0
= 3930 70
= 1 3929
mul0 1
law 3933
refl 3922
law 3935
subst 3932 3922 0 3934 3936
refl 3929
law 3938
subst 3931 0 3922 3937 3939
= 1 3930
mul0 5
law 3942
subst 3941 3929 0 3943 3939
subst 3928 3929 3923 3940 3944
mul0 59
law 3946
subst 3927 0 3923 3945 3947
mp 3924 3925 3948
* 112 17
* 3950 6
= 3951 1
+ 82 69
* 3950 5
+ 3954 3950
= 3955 1
+ 83 69
* 112 69
+ 3958 3950
= 3959 1
+ 59 5
* 17 3961
+ 69 17
* 112 3963
= 3964 3418
* 17 6
= 1 3966
mulS 5 1
law 3968
refl 3916
law 3970
subst 3967 3916 3961 3969 3971
refl 3962
law 3973
subst 3965 3961 3916 3972 3974
= 1 3964
+ 69 1
* 112 3977
+ 3958 3418
= 3978 3979
* 127 8
* 127 5
+ 3982 3265
= 3981 3983
all 3984
spec 74 17 506
spec 3985 59 3986
spec 3980 5 3987
subst 3976 3962 3957 3988 3974
subst 3960 3962 3917 3975 3989
+ 1 3950
= 3955 3991
refl 3953
law 3993
subst 3992 82 83 506 3994
subst 3956 3957 3917 3990 3995
mulS 69 1
law 3997
subst 3952 3953 3917 3996 3998
intro 3999
gen 4000
mp 3920 3949 4001
gen 4002
gen 4003
mp 87 3914 4004
intro 4005
+ 112 17
* 4007 5
= 4008 1
* 1 18
* 5 4007
= 4011 1
+ 3410 64
+ 3264 3311
= 4014 1
+ 70 64
+ 148 3311
+ 148 1
= 4017 4018
spec 66 1 506
spec 65 5 4020
refl 4016
law 4022
subst 4019 64 59 4021 4023
+ 1 3311
= 4014 4025
spec 65 17 4020
refl 4013
law 4028
subst 4026 3410 70 4027 4029
subst 4015 4016 77 4024 4030
* 5 113
+ 3264 59
= 4032 4033
spec 74 1 506
spec 73 17 4035
spec 4034 5 4036
subst 4012 4013 77 4031 4037
* 4007 1
* 1 4007
= 4039 4040
spec 66 18 506
spec 4041 1 4042
subst 4009 4010 77 4038 4043
gen 4044
gen 4045
gen 4046
mp 81 4006 4047
intro 4048
* 17 3039
* 17 176
+ 69 4051
= 4050 4052
imp 72 4053
all 4054
* 5 2806
+ 59 3929
= 4056 4057
ind 72
* 17 2808
= 4060 1
= 69 1
+ 59 0
+ 69 0
= 4064 3977
refl 4063
law 4066
subst 4065 0 3929 3944 4067
= 1 4064
add0 59
law 4070
subst 4069 4063 59 4071 4067
subst 4062 4063 4057 4068 4072
= 4060 70
refl 4056
law 4075
subst 4074 2806 1 2812 4076
subst 4061 59 4057 4073 4077
mp 4058 4059 4078
* 112 3053
= 4080 1
* 17 9
s 18
* 112 4083
= 4084 1
+ 68 17
* 112 18
+ 4087 112
= 4088 1
+ 71 17
+ 3950 148
+ 4091 112
= 4092 1
+ 70 17
+ 69 4094
+ 148 112
+ 3950 4096
+ 3950 1
= 4097 4098
* 112 6
= 1 4100
mulS 17 1
law 4102
refl 4051
law 4104
subst 4101 4051 4094 4103 4105
refl 4095
law 4107
subst 4099 4094 4051 4106 4108
+ 4091 1
+ 3950 4018
= 4110 4111
* 127 112
+ 4113 5
+ 4114 1
+ 4113 8
= 4115 4116
all 4117
spec 23 69 506
spec 4118 70 4119
spec 4112 17 4120
subst 4093 4095 4052 4109 4121
= 4088 2126
refl 4086
law 4124
subst 4123 68 71 506 4125
subst 4089 4090 4052 4122 4126
mulS 17 8
law 4128
subst 4085 4086 4052 4127 4129
= 4080 3418
addS 5 1
law 4132
refl 4050
law 4134
subst 4131 3039 9 4133 4135
subst 4081 4082 4052 4130 4136
intro 4137
gen 4138
mp 4055 4079 4139
gen 4140
gen 4141
mp 75 4049 4142
intro 4143
* 176 5
= 3916 4145
imp 65 4146
all 4147
= 3922 48
ind 65
= 3929 1
* 0 5
= 1 4152
spec 49 1 506
refl 48
law 4155
subst 4153 48 0 4154 4156
subst 4151 0 48 4157 3934
mp 4149 4150 4158
= 3966 1
= 3963 1
+ 64 5
* 6 17
= 1 4163
spec 62 1 506
spec 61 5 4165
refl 4145
law 4167
subst 4164 4145 4162 4166 4168
= 3963 42
refl 3961
law 4171
subst 4170 59 64 506 4172
subst 4161 4162 4145 4169 4173
subst 4160 3961 4145 4174 3969
intro 4175
gen 4176
mp 4148 4159 4177
gen 4178
mp 67 4144 4179
intro 4180
* 6 176
+ 3916 176
= 4182 4183
imp 61 4184
all 4185
* 176 0
+ 3922 0
= 4187 4188
ind 61
* 6 0
= 4191 1
+ 3929 0
= 1 4193
add0 3922
law 4195
refl 4188
law 4197
subst 4194 4188 3922 4196 4198
subst 3928 3922 4188 4199 3937
mul0 176
law 4201
subst 4192 0 4188 4200 4202
mp 4189 4190 4203
* 159 6
= 4205 1
+ 58 6
* 159 5
+ 4208 159
= 4209 1
+ 60 6
+ 69 5
+ 4212 159
= 4213 1
+ 60 5
s 4215
+ 4212 17
s 4217
= 4218 1
+ 3961 1
s 4220
+ 3963 5
s 4222
= 4223 1
+ 3961 176
+ 3963 6
= 4226 3041
refl 4225
law 4228
subst 4227 3961 3916 3972 4229
= 1 4226
addS 3961 1
law 4232
subst 4231 4225 4221 4233 4229
subst 4224 4225 4183 4230 4234
= 4218 176
+ 4212 1
+ 3977 5
= 4237 4238
+ 3950 5
+ 4240 1
+ 4098 5
= 4241 4242
all 4243
spec 29 59 506
spec 4244 1 4245
spec 4239 5 4246
refl 4216
law 4248
subst 4236 4215 4220 4247 4249
subst 4219 4221 4183 4235 4250
addS 60 5
law 4252
subst 4214 4216 4183 4251 4253
= 4209 3045
refl 4207
law 4256
subst 4255 58 60 506 4257
subst 4210 4211 4183 4254 4258
mulS 6 1
law 4260
subst 4206 4207 4183 4259 4261
intro 4262
gen 4263
mp 4186 4204 4264
gen 4265
mp 63 4181 4266
intro 4267
* 51 176
= 4269 176
imp 56 4270
all 4271
* 51 0
= 4273 0
ind 56
mul0 51
law 4276
mp 4274 4275 4277
* 51 6
= 4279 1
+ 55 51
+ 331 51
= 4282 1
+ 55 0
s 4284
+ 331 0
s 4286
= 4287 1
s 55
= 332 176
refl 4289
law 4291
subst 4290 55 1 506 4292
= 4287 176
add0 55
law 4295
refl 4285
law 4297
subst 4294 4284 55 4296 4298
subst 4288 4289 176 4293 4299
addS 55 0
law 4301
subst 4283 4285 176 4300 4302
mulS 51 1
law 4304
subst 4280 4281 176 4303 4305
intro 4306
gen 4307
mp 4272 4278 4308
mp 57 4268 4309
intro 4310
* 5 51
= 4312 1
+ 3922 1
+ 3929 5
= 4315 1
= 4315 13
refl 4314
law 4318
subst 4317 3922 0 3934 4319
subst 4316 2 1 3902 4320
mulS 1 0
law 4322
subst 4313 4314 1 4321 4323
gen 4324
mp 54 4311 4325
intro 4326
* 0 176
= 4328 0
imp 49 4329
all 4330
* 0 0
= 4332 0
ind 49
mul0 0
law 4335
mp 4333 4334 4336
* 0 6
= 4338 1
+ 48 0
+ 4152 0
= 4341 1
add0 48
law 4343
subst 4342 48 0 506 4344
mulS 0 1
law 4346
subst 4339 4340 0 4345 4347
intro 4348
gen 4349
mp 4331 4337 4350
mp 50 4327 4351
intro 4352
= 113 25
imp 4354 2122
= 128 8
= 127 5
imp 4356 4357
all 4358
spec 40 17 506
spec 4359 5 4360
spec 4355 1 4361
= 135 1
= 3157 1
spec 14 5 2801
subst 4364 13 8 4365 506
subst 4363 42 8 4366 3200
mp 36 4362 4367
intro 4368
gen 4369
gen 4370
gen 4371
mp 47 4353 4372
intro 4373
+ 17 176
= 4375 3039
imp 4376 37
imp 38 4377
all 4378
= 2808 2806
imp 4380 104
ind 38
subst 3882 2806 1 2812 506
subst 1948 2808 1 4383 3062
intro 4384
mp 4381 4382 4385
= 3152 9
inj 25 8
law 4388
+ 112 6
= 4390 1
subst 4391 3039 9 4133 506
= 1 4390
addS 17 1
law 4394
refl 4375
law 4396
subst 4393 4375 3152 4395 4397
subst 3155 4375 9 4392 4398
mp 4387 4389 4399
mp 36 506 4400
intro 4401
intro 4402
gen 4403
mp 4379 4386 4404
gen 4405
gen 4406
mp 41 4374 4407
intro 4408
+ 112 18
= 4410 1
+ 4007 5
= 4412 1
+ 421 1
+ 17 112
+ 4415 1
+ 17 113
= 4416 4417
spec 3669 17 3670
spec 4418 1 4419
= 4412 13
spec 3168 5 3169
refl 19
law 4423
subst 4421 18 421 4422 4424
subst 4413 4414 31 4420 4425
= 1 4412
+ 4007 1
+ 112 25
= 4428 4429
= 3806 3711
all 4431
spec 23 17 506
spec 4432 5 4433
spec 4430 1 4434
subst 4427 19 20 4435 4424
subst 4411 19 31 4426 4436
gen 4437
gen 4438
gen 4439
mp 35 4409 4440
intro 4441
+ 17 13
+ 135 17
= 1 4444
spec 4432 1 4433
spec 3668 5 4446
refl 26
law 4448
subst 4445 26 4443 4447 4449
= 4410 113
refl 20
law 4452
subst 4451 8 13 3073 4453
subst 4411 4443 26 4450 4454
subst 4413 20 26 4455 4435
gen 4456
gen 4457
gen 4458
mp 30 4442 4459
intro 4460
+ 18 176
+ 17 3039
= 4462 4463
imp 21 4464
all 4465
+ 8 0
+ 5 2806
= 4467 4468
ind 21
+ 18 0
= 4471 1
= 18 25
= 1 2808
refl 2806
law 4475
subst 4474 2806 1 2812 4476
refl 8
law 4478
subst 4473 1 2806 4477 4479
add0 8
law 4481
subst 4472 8 4468 4480 4482
mp 4469 4470 4483
+ 4007 6
= 4485 1
s 19
s 4412
= 4488 1
s 20
s 4410
= 4491 1
+ 17 9
+ 112 4083
= 4494 113
= 1 3053
subst 4496 3039 9 4133 3121
refl 4493
law 4498
subst 4495 9 3039 4497 4499
= 1 4494
addS 17 8
law 4502
subst 4501 4493 4490 4503 4499
subst 4492 4493 4463 4500 4504
= 4488 176
refl 4487
law 4507
subst 4506 19 20 506 4508
subst 4489 4490 4463 4505 4509
addS 18 1
law 4511
subst 4486 4487 4463 4510 4512
intro 4513
gen 4514
mp 4466 4484 4515
gen 4516
gen 4517
mp 24 4461 4518
intro 4519
+ 176 5
= 3039 4521
imp 14 4522
all 4523
= 2806 2
ind 14
+ 0 5
= 1 4527
refl 2
law 4529
subst 4528 2 1 3902 4530
subst 3880 1 2 4531 2812
mp 4525 4526 4532
= 4083 1
s 13
+ 6 17
= 1 4536
spec 11 1 506
spec 10 5 4538
refl 4521
law 4540
subst 4537 4521 4535 4539 4541
= 4083 176
refl 9
law 4544
subst 4543 8 13 506 4545
subst 4534 4535 4521 4542 4546
subst 3054 9 4521 4547 4133
intro 4548
gen 4549
mp 4524 4533 4550
gen 4551
mp 16 4520 4552
intro 4553
+ 6 176
s 3039
= 4555 4556
imp 10 4557
all 4558
+ 176 0
= 4560 2807
ind 10
+ 6 0
= 4563 1
subst 3003 1 2806 4477 3028
add0 176
law 4566
subst 4564 176 2807 4565 4567
mp 4561 4562 4568
+ 159 6
= 4570 1
s 7
s 3055
= 4573 1
s 9
s 4083
= 4576 176
refl 4575
law 4578
subst 4577 9 3039 4497 4579
= 4573 176
refl 4572
law 4582
subst 4581 7 9 506 4583
subst 4574 4575 4556 4580 4584
addS 6 1
law 4586
subst 4571 4572 4556 4585 4587
intro 4588
gen 4589
mp 4559 4569 4590
gen 4591
mp 12 4554 4592
intro 4593
+ 0 176
= 4595 176
imp 3 4596
all 4597
+ 0 0
= 4599 0
ind 3
add0 0
law 4602
mp 4600 4601 4603
+ 0 6
= 4605 1
s 2
s 4527
= 4608 176
refl 4607
law 4610
subst 4609 2 1 506 4611
addS 0 1
law 4613
subst 4606 4607 176 4612 4614
intro 4615
gen 4616
mp 4598 4604 4617
mp 4 4594 4618"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ n2)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)) → False)) → False) → False)) → False) → (((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n8) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n16)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n8) * n1))) + n17)) → False)) → False) → False)) → False) → (((((n16 + n15) = n17) → False) → ((n17 + n15) = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)) → False)) → False) → False)) → False) → (((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ n2))) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)))) ∧ ((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n8) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n8) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n8)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n16)))) ∧ (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n8) * n1))) + n17)))) ∧ ((((n16 + n15) = n17) → False) → ((n17 + n15) = n16)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n2) * n1))) + n12)))) ∧ ((((n11 + n10) = n12) → False) → ((n12 + n10) = n11)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n10))))))))))))))) ∧ (n3 = (n4 * n5))))))))))) :=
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
