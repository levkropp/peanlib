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
v n4
s 23
+ 24 3
v n5
s 26
* 27 5
s 28
= 25 29
imp 30 9
all 31
imp 32 9
* 3 29
+ 34 23
= 13 35
imp 36 9
all 37
imp 38 9
imp 39 9
imp 33 40
imp 41 9
s 5
+ 43 3
v n6
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
v n3
s 52
* 53 23
s 54
= 51 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 13
= 26 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
+ 53 3
= 69 29
imp 70 9
all 71
imp 72 9
+ 34 52
= 13 74
imp 75 9
all 76
imp 77 9
imp 78 9
imp 73 79
imp 80 9
v n16
* 27 82
s 83
= 51 84
imp 85 9
all 86
imp 87 9
v n17
* 3 84
+ 90 13
= 89 91
imp 92 9
all 93
imp 94 9
imp 95 9
imp 88 96
imp 97 9
v n10
s 99
* 100 82
s 101
= 44 102
imp 103 9
all 104
imp 105 9
* 3 102
+ 107 5
= 89 108
imp 109 9
all 110
imp 111 9
imp 112 9
imp 106 113
imp 114 9
+ 5 13
= 116 3
imp 117 9
+ 3 13
= 119 5
imp 118 120
imp 121 9
imp 115 122
imp 123 9
imp 124 9
imp 98 125
imp 126 9
imp 127 9
all 128
imp 129 9
imp 130 9
all 131
imp 132 9
* 13 5
s 134
+ 135 3
s 53
* 137 23
s 138
= 136 139
imp 140 9
all 141
imp 142 9
* 3 139
+ 144 134
= 26 145
imp 146 9
all 147
imp 148 9
imp 149 9
imp 143 150
imp 151 9
imp 152 9
imp 133 153
imp 154 9
imp 155 9
imp 68 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
imp 49 164
all 165
imp 166 9
imp 81 167
imp 168 9
imp 169 9
imp 22 170
imp 171 9
imp 172 9
all 173
imp 174 9
imp 175 9
all 176
imp 177 9
imp 178 153
imp 179 9
imp 180 9
imp 68 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 186 9
all 187
imp 188 9
imp 49 189
all 190
imp 191 9
imp 42 192
imp 193 9
imp 194 9
imp 22 195
imp 196 9
imp 197 9
all 198
imp 199 9
imp 200 9
all 201
imp 202 9
imp 81 192
imp 204 9
imp 205 9
imp 22 206
imp 207 9
imp 208 9
all 209
imp 210 9
imp 211 9
all 212
imp 213 9
= 5 3
imp 214 215
imp 203 216
all 217
all 218
all 219
all 220
all 221"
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
= 346 332
imp 347 89
all 348
imp 349 89
+ 337 112
= 17 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 350 356
imp 357 89
= 7 0
imp 359 89
all 360
imp 361 89
* 214 5
s 363
= 346 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 112
= 17 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
v n6
= 7 378
imp 379 89
all 380
imp 381 89
v n14
* 214 383
s 384
= 160 385
imp 386 89
all 387
imp 388 89
v n15
* 1 385
+ 391 17
= 390 392
imp 393 89
all 394
imp 395 89
imp 396 89
imp 389 397
imp 398 89
v n10
s 400
* 401 383
s 402
= 7 403
imp 404 89
all 405
imp 406 89
* 1 403
+ 408 5
= 390 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
+ 5 17
= 417 1
imp 418 89
= 42 5
imp 419 420
imp 421 89
imp 416 422
imp 423 89
imp 424 89
imp 399 425
imp 426 89
imp 427 89
all 428
imp 429 89
imp 430 89
all 431
imp 432 89
s 69
+ 434 1
s 234
* 436 127
s 437
= 435 438
imp 439 89
all 440
imp 441 89
* 1 438
+ 443 69
= 213 444
imp 445 89
all 446
imp 447 89
imp 448 89
imp 442 449
imp 450 89
imp 451 89
imp 433 452
imp 453 89
imp 454 89
imp 309 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 460 89
all 461
imp 462 89
imp 382 463
all 464
imp 465 89
imp 377 466
imp 467 89
imp 468 89
imp 345 469
imp 470 89
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 477 452
imp 478 89
imp 479 89
imp 309 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
imp 362 488
all 489
imp 490 89
imp 358 491
imp 492 89
imp 493 89
imp 345 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
= 1 51
imp 502 503
all 504
all 505
all 506
s 211
* 508 5
s 509
= 346 510
imp 511 89
all 512
imp 513 89
* 1 510
+ 515 112
= 17 516
imp 517 89
all 518
imp 519 89
imp 520 89
imp 514 521
imp 522 89
= 7 214
imp 524 89
all 525
imp 526 89
* 214 390
s 528
= 160 529
imp 530 89
all 531
imp 532 89
v n16
* 1 529
+ 535 17
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
* 401 390
s 544
= 7 545
imp 546 89
all 547
imp 548 89
* 1 545
+ 550 5
= 534 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 549 556
imp 557 89
imp 558 422
imp 559 89
imp 560 89
imp 543 561
imp 562 89
imp 563 89
all 564
imp 565 89
imp 566 89
all 567
imp 568 89
imp 569 452
imp 570 89
imp 571 89
imp 309 572
imp 573 89
imp 574 89
all 575
imp 576 89
imp 577 89
all 578
imp 579 89
imp 382 580
all 581
imp 582 89
imp 377 583
imp 584 89
imp 585 89
imp 345 586
imp 587 89
imp 588 89
all 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 452
imp 595 89
imp 596 89
imp 309 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 527 605
all 606
imp 607 89
imp 523 608
imp 609 89
imp 610 89
imp 345 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
s 378
* 620 5
s 621
= 212 622
imp 623 89
all 624
imp 625 89
* 1 622
+ 627 127
= 17 628
imp 629 89
all 630
imp 631 89
imp 632 89
imp 626 633
imp 634 89
v n7
= 7 636
imp 637 89
all 638
imp 639 89
v n17
* 214 641
s 642
= 160 643
imp 644 89
all 645
imp 646 89
v n18
* 1 643
+ 649 17
= 648 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 647 655
imp 656 89
* 401 641
s 658
= 7 659
imp 660 89
all 661
imp 662 89
* 1 659
+ 664 5
= 648 665
imp 666 89
all 667
imp 668 89
imp 669 89
imp 663 670
imp 671 89
imp 672 422
imp 673 89
imp 674 89
imp 657 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 683 452
imp 684 89
imp 685 89
imp 309 686
imp 687 89
imp 688 89
all 689
imp 690 89
imp 691 89
all 692
imp 693 89
imp 382 694
all 695
imp 696 89
imp 377 697
imp 698 89
imp 699 89
imp 345 700
imp 701 89
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 708 452
imp 709 89
imp 710 89
imp 309 711
imp 712 89
imp 713 89
all 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 640 719
all 720
imp 721 89
imp 635 722
imp 723 89
imp 724 89
imp 345 725
imp 726 89
imp 727 89
all 728
imp 729 89
imp 730 89
all 731
imp 732 89
= 346 622
imp 734 89
all 735
imp 736 89
+ 627 112
= 17 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 737 743
imp 744 89
v n12
* 214 746
s 747
= 160 748
imp 749 89
all 750
imp 751 89
v n13
* 1 748
+ 754 17
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
v n11
s 763
* 764 746
s 765
= 7 766
imp 767 89
all 768
imp 769 89
* 1 766
+ 771 5
= 753 772
imp 773 89
all 774
imp 775 89
imp 776 89
imp 770 777
imp 778 89
imp 779 422
imp 780 89
imp 781 89
imp 762 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 787 89
all 788
imp 789 89
imp 790 452
imp 791 89
imp 792 89
imp 309 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 798 89
all 799
imp 800 89
imp 640 801
all 802
imp 803 89
imp 745 804
imp 805 89
imp 806 89
imp 345 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 89
all 813
imp 814 89
= 17 59
imp 816 89
imp 815 817
imp 818 89
imp 819 89
imp 733 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
imp 619 828
all 829
all 830
all 831
all 832
* 214 400
s 834
= 160 835
imp 836 89
all 837
imp 838 89
* 1 835
+ 840 17
= 763 841
imp 842 89
all 843
imp 844 89
imp 845 89
imp 839 846
imp 847 89
v n9
s 849
* 850 400
s 851
= 7 852
imp 853 89
all 854
imp 855 89
* 1 852
+ 857 5
= 763 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 856 863
imp 864 89
imp 865 422
imp 866 89
imp 867 89
imp 848 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 876 452
imp 877 89
imp 878 89
imp 309 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 884 89
all 885
imp 886 89
imp 362 887
all 888
imp 889 89
imp 358 890
imp 891 89
imp 892 89
imp 345 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 503
all 902
all 903
all 904
all 905
* 214 763
s 907
= 160 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 17
= 746 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
* 401 763
s 922
= 7 923
imp 924 89
all 925
imp 926 89
* 1 923
+ 928 5
= 746 929
imp 930 89
all 931
imp 932 89
imp 933 89
imp 927 934
imp 935 89
imp 936 422
imp 937 89
imp 938 89
imp 921 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 452
imp 948 89
imp 949 89
imp 309 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 527 958
all 959
imp 960 89
imp 523 961
imp 962 89
imp 963 89
imp 345 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
* 214 753
s 973
= 160 974
imp 975 89
all 976
imp 977 89
* 1 974
+ 979 17
= 383 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 978 985
imp 986 89
s 746
* 988 753
s 989
= 7 990
imp 991 89
all 992
imp 993 89
* 1 990
+ 995 5
= 383 996
imp 997 89
all 998
imp 999 89
imp 1000 89
imp 994 1001
imp 1002 89
imp 1003 422
imp 1004 89
imp 1005 89
imp 987 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 452
imp 1015 89
imp 1016 89
imp 309 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 640 1025
all 1026
imp 1027 89
imp 635 1028
imp 1029 89
imp 1030 89
imp 345 1031
imp 1032 89
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
v n8
* 620 1040
s 1041
= 160 1042
imp 1043 89
all 1044
imp 1045 89
* 1 1042
+ 1047 17
= 849 1048
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
imp 1046 1053
imp 1054 89
s 636
* 1056 1040
s 1057
= 7 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 5
= 849 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
imp 1071 422
imp 1072 89
imp 1073 89
imp 1055 1074
imp 1075 89
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 817
imp 1083 89
imp 1084 89
imp 1039 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 972 1093
all 1094
all 1095
all 1096
all 1097
all 1098
= 135 17
imp 1100 89
= 18 112
imp 1101 1102
= 25 112
imp 115 1104
imp 1105 104
imp 1103 1106
all 1107
all 1108
all 1109
all 1110
* 214 636
s 1112
= 160 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 17
= 1040 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
* 620 636
s 1127
= 7 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 5
= 1040 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
+ 5 112
= 1142 1
imp 1143 89
+ 1 112
= 1145 5
imp 1144 1146
imp 1147 89
imp 1141 1148
imp 1149 89
imp 1150 89
imp 1126 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1141 422
imp 1160 89
imp 1161 89
imp 1126 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 104
imp 1159 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
= 212 364
imp 1179 89
all 1180
imp 1181 89
+ 369 127
= 17 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1182 1188
imp 1189 89
imp 382 801
all 1191
imp 1192 89
imp 1190 1193
imp 1194 89
imp 1195 89
imp 345 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 377 1193
imp 1205 89
imp 1206 89
imp 345 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1215 104
imp 1204 1216
all 1217
all 1218
all 1219
all 1220
all 1221
all 1222
* 214 534
s 1224
= 160 1225
imp 1226 89
all 1227
imp 1228 89
* 1 1225
+ 1230 17
= 641 1231
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
imp 1229 1236
imp 1237 89
* 401 534
s 1239
= 7 1240
imp 1241 89
all 1242
imp 1243 89
* 1 1240
+ 1245 5
= 641 1246
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
imp 1244 1251
imp 1252 89
imp 1253 422
imp 1254 89
imp 1255 89
imp 1238 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 452
imp 1265 89
imp 1266 89
imp 309 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 382 1275
all 1276
imp 1277 89
imp 377 1278
imp 1279 89
imp 1280 89
imp 345 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 452
imp 1290 89
imp 1291 89
imp 309 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 382 1300
all 1301
imp 1302 89
imp 1190 1303
imp 1304 89
imp 1305 89
imp 345 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 377 1303
imp 1315 89
imp 1316 89
imp 345 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 104
imp 1314 1326
all 1327
all 1328
s 214
* 1330 5
s 1331
= 212 1332
imp 1333 89
all 1334
imp 1335 89
* 1 1332
+ 1337 127
= 17 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1336 1343
imp 1344 89
= 7 620
imp 1346 89
all 1347
imp 1348 89
imp 1349 1300
all 1350
imp 1351 89
imp 1345 1352
imp 1353 89
imp 1354 89
imp 345 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
= 346 1332
imp 1364 89
all 1365
imp 1366 89
+ 1337 112
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1367 1373
imp 1374 89
imp 1375 1352
imp 1376 89
imp 1377 89
imp 345 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 104
imp 1363 1387
all 1388
all 1389
imp 1329 1390
all 1391
= 212 332
imp 1393 89
all 1394
imp 1395 89
+ 337 127
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 362 605
all 1405
imp 1406 89
imp 1404 1407
imp 1408 89
imp 1409 89
imp 345 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 358 1407
imp 1419 89
imp 1420 89
imp 345 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1429 104
imp 1418 1430
all 1431
all 1432
ind 1329
= 17 1
= 1 5
imp 362 1300
all 1437
imp 1438 89
imp 358 1439
imp 1440 89
imp 1441 89
imp 345 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 503
= 648 392
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 389 1456
imp 1457 89
= 648 409
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 407 1463
imp 1464 89
imp 1465 422
imp 1466 89
imp 1467 89
imp 1458 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 452
imp 1477 89
imp 1478 89
imp 309 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 382 1487
all 1488
imp 1489 89
imp 377 1490
imp 1491 89
imp 1492 89
imp 345 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 452
imp 1502 89
imp 1503 89
imp 309 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
imp 362 1512
all 1513
imp 1514 89
imp 358 1515
imp 1516 89
imp 1517 89
imp 345 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 503
all 1527
hyp
spec 506 112 1529
spec 1528 17 1530
spec 1451 1 1531
mp 1429 1532 1529
refl 1
law 1534
subst 1436 1 51 1533 1535
spec 1451 5 1531
mp 1418 1537 1529
subst 1435 51 1 1536 1538
intro 1539
intro 1540
gen 1541
gen 1542
mp 1433 1434 1543
* 1056 5
s 1545
= 212 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 127
= 17 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
= 7 1040
imp 1560 89
all 1561
imp 1562 89
* 214 648
s 1564
= 160 1565
imp 1566 89
all 1567
imp 1568 89
v n19
* 1 1565
+ 1571 17
= 1570 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1569 1577
imp 1578 89
* 401 648
s 1580
= 7 1581
imp 1582 89
all 1583
imp 1584 89
* 1 1581
+ 1586 5
= 1570 1587
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
imp 1585 1592
imp 1593 89
imp 1594 422
imp 1595 89
imp 1596 89
imp 1579 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 452
imp 1606 89
imp 1607 89
imp 309 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 382 1616
all 1617
imp 1618 89
imp 377 1619
imp 1620 89
imp 1621 89
imp 345 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 452
imp 1631 89
imp 1632 89
imp 309 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1563 1641
all 1642
imp 1643 89
imp 1559 1644
imp 1645 89
imp 1646 89
imp 345 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
= 346 1546
imp 1656 89
all 1657
imp 1658 89
+ 1551 112
= 17 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 1563 1025
all 1668
imp 1669 89
imp 1667 1670
imp 1671 89
imp 1672 89
imp 345 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
= 112 59
imp 1682 89
imp 1681 1683
imp 1684 89
imp 1685 89
imp 1655 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
s 620
* 1694 5
s 1695
= 346 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 112
= 17 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
= 7 1056
imp 1710 89
all 1711
imp 1712 89
imp 1713 719
all 1714
imp 1715 89
imp 1709 1716
imp 1717 89
imp 1718 89
imp 345 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
s 1040
* 1728 5
s 1729
= 212 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
= 7 849
imp 1744 89
all 1745
imp 1746 89
* 214 1570
s 1748
= 160 1749
imp 1750 89
all 1751
imp 1752 89
v n20
* 1 1749
+ 1755 17
= 1754 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1753 1761
imp 1762 89
* 401 1570
s 1764
= 7 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 5
= 1754 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
imp 1778 422
imp 1779 89
imp 1780 89
imp 1763 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 452
imp 1790 89
imp 1791 89
imp 309 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 382 1800
all 1801
imp 1802 89
imp 377 1803
imp 1804 89
imp 1805 89
imp 345 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 452
imp 1815 89
imp 1816 89
imp 309 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1747 1825
all 1826
imp 1827 89
imp 1743 1828
imp 1829 89
imp 1830 89
imp 345 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
= 346 1730
imp 1840 89
all 1841
imp 1842 89
+ 1735 112
= 17 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
s 753
* 1852 383
s 1853
= 7 1854
imp 1855 89
all 1856
imp 1857 89
* 1 1854
+ 1859 5
= 390 1860
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
imp 1858 1865
imp 1866 89
imp 1867 422
imp 1868 89
imp 1869 89
imp 399 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 452
imp 1879 89
imp 1880 89
imp 309 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1747 1889
all 1890
imp 1891 89
imp 1851 1892
imp 1893 89
imp 1894 89
imp 345 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 817
imp 1904 89
imp 1905 89
imp 1839 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1727 1914
imp 527 1641
all 1916
imp 1917 89
imp 523 1918
imp 1919 89
imp 1920 89
imp 345 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
* 214 1754
s 1930
= 160 1931
imp 1932 89
all 1933
imp 1934 89
v n21
* 1 1931
+ 1937 17
= 1936 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
imp 1935 1943
imp 1944 89
* 401 1754
s 1946
= 7 1947
imp 1948 89
all 1949
imp 1950 89
* 1 1947
+ 1952 5
= 1936 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
imp 1951 1958
imp 1959 89
imp 1960 422
imp 1961 89
imp 1962 89
imp 1945 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 452
imp 1972 89
imp 1973 89
imp 309 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 382 1982
all 1983
imp 1984 89
imp 377 1985
imp 1986 89
imp 1987 89
imp 345 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 452
imp 1997 89
imp 1998 89
imp 309 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 640 2007
all 2008
imp 2009 89
imp 635 2010
imp 2011 89
imp 2012 89
imp 345 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
* 764 390
s 2022
= 7 2023
imp 2024 89
all 2025
imp 2026 89
* 1 2023
+ 2028 5
= 534 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2027 2034
imp 2035 89
imp 2036 422
imp 2037 89
imp 2038 89
imp 543 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 452
imp 2048 89
imp 2049 89
imp 309 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 640 2058
all 2059
imp 2060 89
imp 745 2061
imp 2062 89
imp 2063 89
imp 345 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 817
imp 2073 89
imp 2074 89
imp 2021 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 1929 2083
all 2084
= 1754 536
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
imp 533 2090
imp 2091 89
= 1754 551
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 549 2097
imp 2098 89
imp 2099 422
imp 2100 89
imp 2101 89
imp 2092 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 452
imp 2111 89
imp 2112 89
imp 309 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 382 2121
all 2122
imp 2123 89
imp 377 2124
imp 2125 89
imp 2126 89
imp 345 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 452
imp 2136 89
imp 2137 89
imp 309 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 527 2146
all 2147
imp 2148 89
imp 523 2149
imp 2150 89
imp 2151 89
imp 345 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
v n22
= 2161 650
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 647 2166
imp 2167 89
= 2161 665
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 663 2173
imp 2174 89
imp 2175 422
imp 2176 89
imp 2177 89
imp 2168 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 452
imp 2187 89
imp 2188 89
imp 309 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 382 2197
all 2198
imp 2199 89
imp 377 2200
imp 2201 89
imp 2202 89
imp 345 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 452
imp 2212 89
imp 2213 89
imp 309 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 640 2222
all 2223
imp 2224 89
imp 635 2225
imp 2226 89
imp 2227 89
imp 345 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
= 641 755
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 752 2241
imp 2242 89
= 641 772
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 770 2248
imp 2249 89
imp 2250 422
imp 2251 89
imp 2252 89
imp 2243 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 452
imp 2262 89
imp 2263 89
imp 309 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 640 2272
all 2273
imp 2274 89
imp 745 2275
imp 2276 89
imp 2277 89
imp 345 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 817
imp 2287 89
imp 2288 89
imp 2236 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2160 2297
all 2298
all 2299
spec 832 127 1529
spec 2300 112 2301
spec 2085 17 2302
spec 1915 5 2303
mp 1363 2304 1529
= 112 17
* 850 5
s 2307
= 212 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 127
= 17 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
= 7 400
imp 2322 89
all 2323
imp 2324 89
imp 2325 2007
all 2326
imp 2327 89
imp 2321 2328
imp 2329 89
imp 2330 89
imp 345 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
= 346 2308
imp 2340 89
all 2341
imp 2342 89
+ 2313 112
= 17 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2343 2349
imp 2350 89
s 383
* 2352 390
s 2353
= 7 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 5
= 534 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
imp 2367 422
imp 2368 89
imp 2369 89
imp 543 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 452
imp 2379 89
imp 2380 89
imp 309 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2325 2389
all 2390
imp 2391 89
imp 2351 2392
imp 2393 89
imp 2394 89
imp 345 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
= 127 59
imp 2404 89
imp 2403 2405
imp 2406 89
imp 2407 89
imp 2339 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
+ 214 1
s 1056
* 2417 5
s 2418
= 2416 2419
imp 2420 89
all 2421
imp 2422 89
* 1 2419
+ 2424 213
= 17 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
imp 2423 2430
imp 2431 89
= 7 1728
imp 2433 89
all 2434
imp 2435 89
imp 2436 1641
all 2437
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 345 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
s 1728
* 2451 5
s 2452
= 346 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 112
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
= 7 850
imp 2467 89
all 2468
imp 2469 89
imp 2470 1825
all 2471
imp 2472 89
imp 2466 2473
imp 2474 89
imp 2475 89
imp 345 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
* 401 5
s 2485
= 212 2486
imp 2487 89
all 2488
imp 2489 89
* 1 2486
+ 2491 127
= 17 2492
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 2490 2497
imp 2498 89
= 7 763
imp 2500 89
all 2501
imp 2502 89
* 214 1936
s 2504
= 160 2505
imp 2506 89
all 2507
imp 2508 89
* 1 2505
+ 2510 17
= 2161 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2509 2516
imp 2517 89
* 401 1936
s 2519
= 7 2520
imp 2521 89
all 2522
imp 2523 89
* 1 2520
+ 2525 5
= 2161 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2524 2531
imp 2532 89
imp 2533 422
imp 2534 89
imp 2535 89
imp 2518 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 452
imp 2545 89
imp 2546 89
imp 309 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 382 2555
all 2556
imp 2557 89
imp 377 2558
imp 2559 89
imp 2560 89
imp 345 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 452
imp 2570 89
imp 2571 89
imp 309 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2503 2580
all 2581
imp 2582 89
imp 2499 2583
imp 2584 89
imp 2585 89
imp 345 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
= 346 2486
imp 2595 89
all 2596
imp 2597 89
+ 2491 112
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2598 2604
imp 2605 89
s 390
* 2607 534
s 2608
= 7 2609
imp 2610 89
all 2611
imp 2612 89
* 1 2609
+ 2614 5
= 641 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2613 2620
imp 2621 89
imp 2622 422
imp 2623 89
imp 2624 89
imp 1238 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 452
imp 2634 89
imp 2635 89
imp 309 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2503 2644
all 2645
imp 2646 89
imp 2606 2647
imp 2648 89
imp 2649 89
imp 345 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 817
imp 2659 89
imp 2660 89
imp 2594 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2484 2669
imp 527 2007
all 2671
imp 2672 89
imp 523 2673
imp 2674 89
imp 2675 89
imp 345 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
* 214 2161
s 2685
= 160 2686
imp 2687 89
all 2688
imp 2689 89
v n23
* 1 2686
+ 2692 17
= 2691 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2690 2698
imp 2699 89
* 401 2161
s 2701
= 7 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 5
= 2691 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 422
imp 2716 89
imp 2717 89
imp 2700 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 452
imp 2727 89
imp 2728 89
imp 309 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 382 2737
all 2738
imp 2739 89
imp 377 2740
imp 2741 89
imp 2742 89
imp 345 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 452
imp 2752 89
imp 2753 89
imp 309 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 640 2762
all 2763
imp 2764 89
imp 635 2765
imp 2766 89
imp 2767 89
imp 345 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
* 764 641
s 2777
= 7 2778
imp 2779 89
all 2780
imp 2781 89
* 1 2778
+ 2783 5
= 648 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2782 2789
imp 2790 89
imp 2791 422
imp 2792 89
imp 2793 89
imp 657 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 452
imp 2803 89
imp 2804 89
imp 309 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 640 2813
all 2814
imp 2815 89
imp 745 2816
imp 2817 89
imp 2818 89
imp 345 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 817
imp 2828 89
imp 2829 89
imp 2776 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2684 2838
all 2839
= 2161 536
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 533 2845
imp 2846 89
= 2161 551
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 549 2852
imp 2853 89
imp 2854 422
imp 2855 89
imp 2856 89
imp 2847 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 452
imp 2866 89
imp 2867 89
imp 309 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 382 2876
all 2877
imp 2878 89
imp 377 2879
imp 2880 89
imp 2881 89
imp 345 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 452
imp 2891 89
imp 2892 89
imp 309 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 527 2901
all 2902
imp 2903 89
imp 523 2904
imp 2905 89
imp 2906 89
imp 345 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
v n24
= 2916 650
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
imp 647 2921
imp 2922 89
= 2916 665
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 663 2928
imp 2929 89
imp 2930 422
imp 2931 89
imp 2932 89
imp 2923 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 452
imp 2942 89
imp 2943 89
imp 309 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 382 2952
all 2953
imp 2954 89
imp 377 2955
imp 2956 89
imp 2957 89
imp 345 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 452
imp 2967 89
imp 2968 89
imp 309 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 640 2977
all 2978
imp 2979 89
imp 635 2980
imp 2981 89
imp 2982 89
imp 345 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
= 1570 755
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 752 2996
imp 2997 89
= 1570 772
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 770 3003
imp 3004 89
imp 3005 422
imp 3006 89
imp 3007 89
imp 2998 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 3016 452
imp 3017 89
imp 3018 89
imp 309 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 640 3027
all 3028
imp 3029 89
imp 745 3030
imp 3031 89
imp 3032 89
imp 345 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 817
imp 3042 89
imp 3043 89
imp 2991 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 2915 3052
all 3053
all 3054
spec 832 378 1529
spec 3055 213 3056
spec 2840 127 3057
spec 2670 17 3058
mp 2450 3059 1529
= 127 112
= 213 127
= 378 1
* 112 17
* 127 112
= 3065 1
= 1 213
refl 127
law 3068
subst 3067 127 59 1529 3069
* 1 112
= 3071 69
= 1 127
+ 620 1
= 3074 2308
imp 3075 89
all 3076
imp 3077 89
+ 2313 378
= 17 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
imp 3078 3084
imp 3085 89
imp 3086 2328
imp 3087 89
imp 3088 89
imp 345 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
+ 1056 1
= 3098 2486
imp 3099 89
all 3100
imp 3101 89
+ 2491 636
= 17 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 2583
imp 3111 89
imp 3112 89
imp 345 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 2606 2583
imp 3122 89
imp 3123 89
imp 345 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
= 127 1
imp 3132 3133
imp 3121 3134
* 764 5
s 3136
= 212 3137
imp 3138 89
all 3139
imp 3140 89
* 1 3137
+ 3142 127
= 17 3143
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
imp 3141 3148
imp 3149 89
= 7 746
imp 3151 89
all 3152
imp 3153 89
imp 3154 2762
all 3155
imp 3156 89
imp 3150 3157
imp 3158 89
imp 3159 89
imp 345 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
= 346 3137
imp 3169 89
all 3170
imp 3171 89
+ 3142 112
= 17 3173
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
imp 3172 3178
imp 3179 89
imp 3180 3157
imp 3181 89
imp 3182 89
imp 345 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 104
imp 3168 3192
all 3193
spec 3194 112 1529
spec 3135 5 3195
mp 3097 3196 1529
mp 2339 3197 1529
refl 112
law 3199
subst 3073 112 5 3198 3200
= 70 69
= 1 112
= 2416 2308
imp 3204 89
all 3205
imp 3206 89
+ 2313 213
= 17 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 3215 2392
imp 3216 89
imp 3217 89
imp 345 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
= 3074 2486
imp 3227 89
all 3228
imp 3229 89
+ 2491 378
= 17 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
imp 3230 3236
imp 3237 89
imp 3238 2647
imp 3239 89
imp 3240 89
imp 345 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
= 112 1
imp 2658 3250
imp 3249 3251
s 534
* 3253 641
s 3254
= 7 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 5
= 648 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
imp 3268 422
imp 3269 89
imp 3270 89
imp 657 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 452
imp 3280 89
imp 3281 89
imp 309 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3154 3290
all 3291
imp 3292 89
imp 3150 3293
imp 3294 89
imp 3295 89
imp 345 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3180 3293
imp 3305 89
imp 3306 89
imp 345 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 104
imp 3304 3316
all 3317
s 641
* 3319 648
s 3320
= 7 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 5
= 1570 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
imp 3334 422
imp 3335 89
imp 3336 89
imp 1579 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
imp 3345 452
imp 3346 89
imp 3347 89
imp 309 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 382 3356
all 3357
imp 3358 89
imp 1190 3359
imp 3360 89
imp 3361 89
imp 345 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 377 3359
imp 3371 89
imp 3372 89
imp 345 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 104
imp 3370 3382
all 3383
all 3384
* 764 1570
s 3386
= 7 3387
imp 3388 89
all 3389
imp 3390 89
* 1 3387
+ 3392 5
= 1754 3393
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
imp 3391 3398
imp 3399 89
imp 3400 422
imp 3401 89
imp 3402 89
imp 1763 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 452
imp 3412 89
imp 3413 89
imp 309 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 382 3422
all 3423
imp 3424 89
imp 1190 3425
imp 3426 89
imp 3427 89
imp 345 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 377 3425
imp 3437 89
imp 3438 89
imp 345 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 104
imp 3436 3448
all 3449
all 3450
all 3451
= 1936 755
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 752 3457
imp 3458 89
= 1936 772
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 770 3464
imp 3465 89
imp 3466 422
imp 3467 89
imp 3468 89
imp 3459 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 452
imp 3478 89
imp 3479 89
imp 309 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 382 3488
all 3489
imp 3490 89
imp 1190 3491
imp 3492 89
imp 3493 89
imp 345 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 377 3491
imp 3503 89
imp 3504 89
imp 345 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 104
imp 3502 3514
all 3515
all 3516
all 3517
all 3518
spec 1222 1040 1529
spec 3519 636 3520
spec 3452 378 3521
spec 3385 378 3522
spec 3318 17 3523
spec 3252 1 3524
mp 3226 3525 1529
mp 2403 3526 1529
refl 17
law 3528
subst 3203 17 1 3527 3529
refl 59
law 3531
subst 3202 1 17 3530 3532
subst 3072 5 112 3201 3533
subst 3066 59 127 3070 3534
subst 3063 3064 127 3535 1529
intro 3536
mp 2404 1529 1529
intro 3538
intro 3539
mp 2406 1529 3540
intro 3541
dne 3542
mp 2404 3537 3543
intro 3544
mp 2403 1529 1529
intro 3546
intro 3547
mp 2406 1529 3548
intro 3549
dne 3550
mp 2403 3545 3551
intro 3552
mp 2407 1529 1529
intro 3554
intro 3555
mp 2409 1529 3556
intro 3557
dne 3558
mp 2407 3553 3559
intro 3560
mp 2339 1529 1529
intro 3562
intro 3563
mp 2409 1529 3564
intro 3565
dne 3566
mp 2339 3561 3567
intro 3568
mp 2410 3569 1529
mp 3062 1529 3570
intro 3571
gen 3572
mp 2412 1529 3573
intro 3574
dne 3575
mp 3061 1529 3576
intro 3577
gen 3578
mp 2415 3060 3579
intro 3580
dne 3581
intro 3582
mp 1682 1529 1529
intro 3584
intro 3585
mp 1684 1529 3586
intro 3587
dne 3588
mp 1682 3583 3589
intro 3590
mp 1681 1529 1529
intro 3592
intro 3593
mp 1684 1529 3594
intro 3595
dne 3596
mp 1681 3591 3597
intro 3598
mp 1685 1529 1529
intro 3600
intro 3601
mp 1687 1529 3602
intro 3603
dne 3604
mp 1685 3599 3605
intro 3606
mp 1655 1529 1529
intro 3608
intro 3609
mp 1687 1529 3610
intro 3611
dne 3612
mp 1655 3607 3613
intro 3614
mp 1688 3615 1529
mp 2306 1529 3616
intro 3617
gen 3618
mp 1690 1529 3619
intro 3620
dne 3621
mp 37 1529 3622
intro 3623
gen 3624
mp 1693 2305 3625
intro 3626
dne 3627
intro 3628
intro 3629
gen 3630
gen 3631
intro 3632
gen 3633
mp 1392 1544 3634
gen 3635
gen 3636
intro 3637
imp 1349 801
all 3639
imp 3640 89
imp 1345 3641
imp 3642 89
imp 3643 89
imp 345 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 1375 3641
imp 3653 89
imp 3654 89
imp 345 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 104
imp 3652 3664
all 3665
all 3666
imp 1219 3667
all 3668
imp 362 958
all 3670
imp 3671 89
imp 1404 3672
imp 3673 89
imp 3674 89
imp 345 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 358 3672
imp 3684 89
imp 3685 89
imp 345 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 104
imp 3683 3695
all 3696
all 3697
ind 1219
imp 362 801
all 3700
imp 3701 89
imp 358 3702
imp 3703 89
imp 3704 89
imp 345 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 503
* 850 753
s 3715
= 7 3716
imp 3717 89
all 3718
imp 3719 89
* 1 3716
+ 3721 5
= 383 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3720 3727
imp 3728 89
imp 3729 422
imp 3730 89
imp 3731 89
imp 987 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 452
imp 3741 89
imp 3742 89
imp 309 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 362 3751
all 3752
imp 3753 89
imp 358 3754
imp 3755 89
imp 3756 89
imp 345 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 503
all 3766
= 390 841
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 839 3772
imp 3773 89
= 390 858
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 856 3779
imp 3780 89
imp 3781 422
imp 3782 89
imp 3783 89
imp 3774 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 452
imp 3793 89
imp 3794 89
imp 309 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 362 3803
all 3804
imp 3805 89
imp 358 3806
imp 3807 89
imp 3808 89
imp 345 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 503
all 3818
all 3819
spec 905 127 1529
spec 3820 112 3821
spec 3767 17 3822
spec 3714 1 3823
mp 3694 3824 1529
subst 1436 1 51 3825 1535
spec 3714 5 3823
mp 3683 3827 1529
subst 1435 51 1 3826 3828
intro 3829
intro 3830
gen 3831
gen 3832
mp 3698 3699 3833
imp 1563 1889
all 3835
imp 3836 89
imp 1559 3837
imp 3838 89
imp 3839 89
imp 345 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
* 1056 849
s 3849
= 160 3850
imp 3851 89
all 3852
imp 3853 89
* 1 3850
+ 3855 17
= 400 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3854 3861
imp 3862 89
* 1728 849
s 3864
= 7 3865
imp 3866 89
all 3867
imp 3868 89
* 1 3865
+ 3870 5
= 400 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3869 3876
imp 3877 89
imp 3878 422
imp 3879 89
imp 3880 89
imp 3863 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 1683
imp 3890 89
imp 3891 89
imp 3848 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3897 89
all 3898
imp 1713 1025
all 3900
imp 3901 89
imp 1709 3902
imp 3903 89
imp 3904 89
imp 345 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 1747 2389
all 3914
imp 3915 89
imp 1743 3916
imp 3917 89
imp 3918 89
imp 345 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
* 1728 400
s 3928
= 160 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 17
= 763 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
imp 3942 868
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 817
imp 3951 89
imp 3952 89
imp 3927 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3913 3961
imp 527 1889
all 3963
imp 3964 89
imp 523 3965
imp 3966 89
imp 3967 89
imp 345 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 640 2644
all 3977
imp 3978 89
imp 635 3979
imp 3980 89
imp 3981 89
imp 345 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
* 620 763
s 3991
= 160 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 17
= 746 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
imp 4005 939
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 817
imp 4014 89
imp 4015 89
imp 3990 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3976 4024
all 4025
imp 527 580
all 4027
imp 4028 89
imp 523 4029
imp 4030 89
imp 4031 89
imp 345 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
* 988 641
s 4041
= 7 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 5
= 648 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
imp 4055 422
imp 4056 89
imp 4057 89
imp 657 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 452
imp 4067 89
imp 4068 89
imp 309 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 640 4077
all 4078
imp 4079 89
imp 635 4080
imp 4081 89
imp 4082 89
imp 345 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
* 620 746
s 4092
= 160 4093
imp 4094 89
all 4095
imp 4096 89
* 1 4093
+ 4098 17
= 753 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4097 4104
imp 4105 89
* 1056 746
s 4107
= 7 4108
imp 4109 89
all 4110
imp 4111 89
* 1 4108
+ 4113 5
= 753 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4112 4119
imp 4120 89
imp 4121 422
imp 4122 89
imp 4123 89
imp 4106 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 817
imp 4133 89
imp 4134 89
imp 4091 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4040 4143
all 4144
all 4145
= 641 914
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 912 4151
imp 4152 89
= 641 929
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 927 4158
imp 4159 89
imp 4160 422
imp 4161 89
imp 4162 89
imp 4153 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 452
imp 4172 89
imp 4173 89
imp 309 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 527 4182
all 4183
imp 4184 89
imp 523 4185
imp 4186 89
imp 4187 89
imp 345 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
= 1570 980
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 978 4201
imp 4202 89
= 1570 996
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 994 4208
imp 4209 89
imp 4210 422
imp 4211 89
imp 4212 89
imp 4203 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 452
imp 4222 89
imp 4223 89
imp 309 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 640 4232
all 4233
imp 4234 89
imp 635 4235
imp 4236 89
imp 4237 89
imp 345 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
= 383 1048
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 1046 4251
imp 4252 89
= 383 1064
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 1062 4258
imp 4259 89
imp 4260 422
imp 4261 89
imp 4262 89
imp 4253 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 817
imp 4272 89
imp 4273 89
imp 4246 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4196 4282
all 4283
all 4284
all 4285
spec 1098 213 1529
spec 4286 127 4287
spec 4146 112 4288
spec 4026 17 4289
spec 3962 5 4290
mp 3652 4291 1529
imp 2325 2644
all 4293
imp 4294 89
imp 2321 4295
imp 4296 89
imp 4297 89
imp 345 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
* 850 763
s 4307
= 160 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 17
= 746 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
imp 4321 939
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 2405
imp 4330 89
imp 4331 89
imp 4306 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 2436 1889
all 4340
imp 4341 89
imp 2432 4342
imp 4343 89
imp 4344 89
imp 345 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 2470 2389
all 4354
imp 4355 89
imp 2466 4356
imp 4357 89
imp 4358 89
imp 345 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 2503 3290
all 4368
imp 4369 89
imp 2499 4370
imp 4371 89
imp 4372 89
imp 345 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
* 401 746
s 4382
= 160 4383
imp 4384 89
all 4385
imp 4386 89
* 1 4383
+ 4388 17
= 753 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4387 4394
imp 4395 89
imp 4396 782
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 817
imp 4405 89
imp 4406 89
imp 4381 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4367 4415
imp 527 2644
all 4417
imp 4418 89
imp 523 4419
imp 4420 89
imp 4421 89
imp 345 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 640 3356
all 4431
imp 4432 89
imp 635 4433
imp 4434 89
imp 4435 89
imp 345 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
* 620 753
s 4445
= 160 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 17
= 383 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
imp 4459 1006
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 817
imp 4468 89
imp 4469 89
imp 4444 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4430 4478
all 4479
imp 527 694
all 4481
imp 4482 89
imp 523 4483
imp 4484 89
imp 4485 89
imp 345 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
* 988 1570
s 4495
= 7 4496
imp 4497 89
all 4498
imp 4499 89
* 1 4496
+ 4501 5
= 1754 4502
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
imp 4500 4507
imp 4508 89
imp 4509 422
imp 4510 89
imp 4511 89
imp 1763 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 452
imp 4521 89
imp 4522 89
imp 309 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 640 4531
all 4532
imp 4533 89
imp 635 4534
imp 4535 89
imp 4536 89
imp 345 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
* 620 383
s 4546
= 160 4547
imp 4548 89
all 4549
imp 4550 89
* 1 4547
+ 4552 17
= 390 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4551 4558
imp 4559 89
* 1056 383
s 4561
= 7 4562
imp 4563 89
all 4564
imp 4565 89
* 1 4562
+ 4567 5
= 390 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 4566 4573
imp 4574 89
imp 4575 422
imp 4576 89
imp 4577 89
imp 4560 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 817
imp 4587 89
imp 4588 89
imp 4545 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4494 4597
all 4598
all 4599
= 1570 914
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 912 4605
imp 4606 89
= 1570 929
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 927 4612
imp 4613 89
imp 4614 422
imp 4615 89
imp 4616 89
imp 4607 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 452
imp 4626 89
imp 4627 89
imp 309 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 527 4636
all 4637
imp 4638 89
imp 523 4639
imp 4640 89
imp 4641 89
imp 345 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
= 1936 980
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 978 4655
imp 4656 89
= 1936 996
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 994 4662
imp 4663 89
imp 4664 422
imp 4665 89
imp 4666 89
imp 4657 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 452
imp 4676 89
imp 4677 89
imp 309 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 640 4686
all 4687
imp 4688 89
imp 635 4689
imp 4690 89
imp 4691 89
imp 345 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4697 89
all 4698
imp 4699 89
= 534 1048
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 1046 4705
imp 4706 89
= 534 1064
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 1062 4712
imp 4713 89
imp 4714 422
imp 4715 89
imp 4716 89
imp 4707 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 817
imp 4726 89
imp 4727 89
imp 4700 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4650 4736
all 4737
all 4738
all 4739
spec 1098 636 1529
spec 4740 378 4741
spec 4600 213 4742
spec 4480 127 4743
spec 4416 17 4744
mp 4353 4745 1529
imp 3086 4295
imp 4747 89
imp 4748 89
imp 345 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 3110 4370
imp 4758 89
imp 4759 89
imp 345 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 2606 4370
imp 4769 89
imp 4770 89
imp 345 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 3133
imp 4768 4780
imp 3154 3356
all 4782
imp 4783 89
imp 3150 4784
imp 4785 89
imp 4786 89
imp 345 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 3180 4784
imp 4796 89
imp 4797 89
imp 345 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 104
imp 4795 4807
all 4808
spec 4809 112 1529
spec 4781 5 4810
mp 4757 4811 1529
mp 4306 4812 1529
subst 3073 112 5 4813 3200
+ 5 127
= 4815 1
imp 4816 89
+ 1 127
= 4818 5
imp 4817 4819
imp 4820 89
imp 936 4821
imp 4822 89
imp 4823 89
imp 4321 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
+ 5 213
= 4833 1
imp 4834 89
+ 1 213
= 4836 5
imp 4835 4837
imp 4838 89
imp 779 4839
imp 4840 89
imp 4841 89
imp 4396 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4404 3250
imp 4850 4851
* 764 753
s 4853
= 160 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 17
= 383 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 1003 1148
imp 4868 89
imp 4869 89
imp 4867 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4867 1006
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 104
imp 4878 4887
all 4888
imp 1867 1148
imp 4890 89
imp 4891 89
imp 399 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 1878 104
imp 4900 4901
all 4902
all 4903
* 620 390
s 4905
= 7 4906
imp 4907 89
all 4908
imp 4909 89
* 1 4906
+ 4911 5
= 534 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 1148
imp 4920 89
imp 4921 89
imp 543 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4919 422
imp 4931 89
imp 4932 89
imp 543 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 104
imp 4930 4942
all 4943
all 4944
all 4945
= 641 1119
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
imp 1117 4951
imp 4952 89
= 641 1134
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 1132 4958
imp 4959 89
imp 4960 1148
imp 4961 89
imp 4962 89
imp 4953 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4960 422
imp 4972 89
imp 4973 89
imp 4953 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 104
imp 4971 4983
all 4984
all 4985
all 4986
all 4987
spec 1177 849 1529
spec 4988 1040 4989
spec 4946 636 4990
spec 4904 378 4991
spec 4889 17 4992
spec 4852 1 4993
mp 4832 4994 1529
mp 4329 4995 1529
subst 3203 17 1 4996 3529
subst 3202 1 17 4997 3532
subst 3072 5 112 4814 4998
subst 3066 59 127 3070 4999
subst 3063 3064 127 5000 1529
intro 5001
mp 4330 1529 3540
intro 5003
dne 5004
mp 2404 5002 5005
intro 5006
mp 4329 1529 1529
intro 5008
intro 5009
mp 4330 1529 5010
intro 5011
dne 5012
mp 4329 5007 5013
intro 5014
mp 4331 1529 1529
intro 5016
intro 5017
mp 4333 1529 5018
intro 5019
dne 5020
mp 4331 5015 5021
intro 5022
mp 4306 1529 1529
intro 5024
intro 5025
mp 4333 1529 5026
intro 5027
dne 5028
mp 4306 5023 5029
intro 5030
mp 4334 5031 1529
mp 3062 1529 5032
intro 5033
gen 5034
mp 4336 1529 5035
intro 5036
dne 5037
mp 3061 1529 5038
intro 5039
gen 5040
mp 4339 4746 5041
intro 5042
dne 5043
intro 5044
mp 3890 1529 3586
intro 5046
dne 5047
mp 1682 5045 5048
intro 5049
mp 3889 1529 1529
intro 5051
intro 5052
mp 3890 1529 5053
intro 5054
dne 5055
mp 3889 5050 5056
intro 5057
mp 3891 1529 1529
intro 5059
intro 5060
mp 3893 1529 5061
intro 5062
dne 5063
mp 3891 5058 5064
intro 5065
mp 3848 1529 1529
intro 5067
intro 5068
mp 3893 1529 5069
intro 5070
dne 5071
mp 3848 5066 5072
intro 5073
mp 3894 5074 1529
mp 2306 1529 5075
intro 5076
gen 5077
mp 3896 1529 5078
intro 5079
dne 5080
mp 37 1529 5081
intro 5082
gen 5083
mp 3899 4292 5084
intro 5085
dne 5086
intro 5087
intro 5088
gen 5089
gen 5090
intro 5091
gen 5092
mp 3669 3834 5093
gen 5094
gen 5095
gen 5096
mp 1223 3638 5097
intro 5098
imp 3878 4821
imp 5100 89
imp 5101 89
imp 3863 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
+ 112 127
= 5110 17
imp 5111 89
+ 17 127
= 5113 112
imp 5112 5114
+ 112 213
= 5116 17
imp 5117 89
+ 17 213
= 5119 112
imp 5118 5120
+ 127 378
= 5122 112
imp 5123 89
+ 112 378
= 5125 127
imp 5124 5126
= 113 127
imp 130 5128
imp 5129 3063
imp 5127 5130
+ 213 5
= 5132 127
imp 5133 89
+ 127 5
= 5135 213
imp 5134 5136
+ 213 1
= 5138 127
imp 5139 89
= 128 213
imp 5140 5141
imp 5142 104
imp 5137 5143
all 5144
+ 378 5
= 5146 17
imp 5147 89
= 18 378
imp 5148 5149
+ 378 1
= 5151 17
imp 5152 89
= 25 378
imp 5153 5154
imp 5155 104
imp 5150 5156
all 5157
all 5158
spec 1110 112 1529
spec 5159 17 5160
spec 5145 213 5161
spec 5131 127 5162
mp 5121 5163 1529
+ 127 213
= 5165 1
imp 5166 89
= 4836 127
imp 5167 5168
= 346 3865
imp 5170 89
all 5171
imp 5172 89
+ 3870 112
= 400 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
= 160 852
imp 5182 89
all 5183
imp 5184 89
+ 857 17
= 763 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 865 104
imp 5193 5194
= 160 923
imp 5196 89
all 5197
imp 5198 89
+ 928 17
= 746 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 936 104
imp 5207 5208
all 5209
* 234 746
s 5211
= 160 5212
imp 5213 89
all 5214
imp 5215 89
* 1 5212
+ 5217 17
= 753 5218
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
imp 5216 5223
imp 5224 89
= 7 5212
imp 5226 89
all 5227
imp 5228 89
+ 5217 5
= 753 5230
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 5229 5235
imp 5236 89
imp 5237 104
imp 5225 5238
all 5239
all 5240
= 383 302
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 300 5246
imp 5247 89
= 383 314
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
imp 313 5253
imp 5254 89
imp 5255 104
imp 5248 5256
all 5257
all 5258
all 5259
spec 327 849 1529
spec 5260 1040 5261
spec 5241 636 5262
spec 5210 1 5263
spec 5195 17 5264
mp 3878 5265 1529
mp 5181 5266 1529
imp 4837 89
imp 5268 4834
= 212 3850
imp 5270 89
all 5271
imp 5272 89
+ 3855 127
= 400 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
= 346 3929
imp 5282 89
all 5283
imp 5284 89
+ 3934 112
= 763 5286
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
imp 5285 5291
imp 5292 89
= 7 3929
imp 5294 89
all 5295
imp 5296 89
+ 3934 5
= 763 5298
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 5297 5303
imp 5304 89
imp 5305 1435
imp 5293 5306
= 7 4308
imp 5308 89
all 5309
imp 5310 89
+ 4313 5
= 746 5312
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5319 104
imp 4321 5320
all 5321
spec 5241 378 5262
spec 5322 5 5323
spec 5307 112 5324
mp 3863 5325 1529
mp 5281 5326 1529
subst 5269 5 112 5327 1529
subst 5169 1 17 5267 5328
mp 5115 5164 5329
intro 5330
mp 4820 1529 1529
intro 5332
intro 5333
mp 5100 1529 5334
intro 5335
dne 5336
mp 4820 5331 5337
intro 5338
mp 3878 1529 1529
intro 5340
intro 5341
mp 5100 1529 5342
intro 5343
dne 5344
mp 3878 5339 5345
intro 5346
mp 5101 1529 1529
intro 5348
intro 5349
mp 5103 1529 5350
intro 5351
dne 5352
mp 5101 5347 5353
intro 5354
mp 3863 1529 1529
intro 5356
intro 5357
mp 5103 1529 5358
intro 5359
dne 5360
mp 3863 5355 5361
intro 5362
mp 5104 5363 1529
mp 3062 1529 5364
intro 5365
gen 5366
mp 5106 1529 5367
intro 5368
dne 5369
mp 3061 1529 5370
intro 5371
gen 5372
mp 5109 1529 5373
intro 5374
dne 5375
intro 5376
mp 1147 1529 1529
intro 5378
intro 5379
mp 1149 1529 5380
intro 5381
dne 5382
mp 1147 5377 5383
intro 5384
mp 1141 1529 1529
intro 5386
intro 5387
mp 1149 1529 5388
intro 5389
dne 5390
mp 1141 5385 5391
intro 5392
mp 1150 1529 1529
intro 5394
intro 5395
mp 1152 1529 5396
intro 5397
dne 5398
mp 1150 5393 5399
intro 5400
mp 1126 1529 1529
intro 5402
intro 5403
mp 1152 1529 5404
intro 5405
dne 5406
mp 1126 5401 5407
intro 5408
mp 1153 5409 1529
mp 2306 1529 5410
intro 5411
gen 5412
mp 1155 1529 5413
intro 5414
dne 5415
mp 37 1529 5416
intro 5417
gen 5418
mp 1158 1529 5419
intro 5420
dne 5421
intro 5422
intro 5423
gen 5424
gen 5425
gen 5426
gen 5427
gen 5428
gen 5429
mp 1178 5099 5430
intro 5431
= 18 25
= 1145 13
= 112 5
imp 5434 5435
all 5436
spec 46 5 1529
spec 5437 1 5438
spec 44 17 5439
+ 112 17
= 5441 1
= 1 135
refl 25
law 5444
subst 5443 25 112 1529 5445
subst 5442 112 25 5446 1529
mp 5433 5440 5447
intro 5448
mp 115 1529 1529
mp 1104 5449 5450
mp 104 1529 5451
intro 5452
= 17 112
= 135 1
= 5135 1
subst 5456 17 112 1529 1529
= 135 13
subst 5458 17 112 1529 5445
subst 5455 113 112 5457 5459
mp 1104 5449 5460
intro 5461
imp 5128 89
all 5463
imp 5464 89
= 128 5
imp 5466 89
all 5467
imp 5468 89
= 8 127
imp 5470 89
all 5471
imp 5472 89
imp 5473 3250
imp 5469 5474
spec 202 17 1529
spec 5475 112 5476
spec 5463 5 1529
mp 1102 5478 1529
intro 5479
mp 5465 5477 5480
spec 130 1 1529
mp 114 5482 1529
intro 5483
mp 132 5481 5484
mp 5454 5462 5485
mp 104 1529 5486
intro 5487
mp 115 5453 5488
intro 5489
dne 5490
intro 5491
mp 1101 1529 1529
mp 1102 5492 5493
mp 104 1529 5494
intro 5495
= 135 113
spec 44 112 5439
= 133 1
= 1 5135
refl 113
law 5501
subst 5500 113 17 1529 5502
subst 5499 17 113 5503 1529
mp 5497 5498 5504
intro 5505
subst 5455 112 17 1529 1529
= 5135 13
subst 5508 112 17 1529 5502
subst 5456 25 17 5507 5509
mp 114 5506 5510
intro 5511
= 5138 5
imp 5513 89
all 5514
imp 5515 89
= 8 213
imp 5517 89
all 5518
imp 5519 89
imp 5520 3133
imp 5516 5521
spec 202 112 1529
spec 5522 17 5523
spec 130 5 1529
mp 1100 5525 1529
intro 5526
mp 132 5524 5527
spec 5463 1 1529
mp 1104 5529 1529
intro 5530
mp 5465 5528 5531
mp 2306 5512 5532
intro 5533
mp 1104 5534 5450
mp 104 1529 5535
intro 5536
mp 104 1529 5505
intro 5538
mp 115 5537 5539
intro 5540
dne 5541
mp 104 1529 5542
intro 5543
mp 1101 5496 5544
intro 5545
dne 5546
intro 5547
intro 5548
gen 5549
gen 5550
gen 5551
gen 5552
mp 1111 5432 5553
intro 5554
imp 3899 89
imp 3950 2405
imp 5557 89
imp 5558 89
imp 3927 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
* 620 112
s 5568
= 160 5569
imp 5570 89
all 5571
imp 5572 89
* 1 5569
+ 5574 17
= 127 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5573 5580
imp 5581 89
* 1694 112
s 5583
= 435 5584
imp 5585 89
all 5586
imp 5587 89
* 1 5584
+ 5589 69
= 127 5590
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
imp 5588 5595
imp 5596 89
imp 5597 89
imp 3950 5598
imp 5599 89
imp 5600 89
imp 5582 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
all 5607
= 212 211
imp 5609 89
all 5610
imp 5611 89
spec 959 112 1529
spec 92 234 1529
mp 5612 5613 5614
= 213 59
imp 5616 89
imp 4329 5617
imp 5618 89
imp 5619 89
imp 4306 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
= 378 59
imp 5629 89
imp 4404 5630
imp 5631 89
imp 5632 89
imp 4381 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 3215 4295
imp 5642 89
imp 5643 89
imp 345 5644
imp 5645 89
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
= 213 70
imp 5653 89
imp 4329 5654
imp 5655 89
imp 5656 89
imp 5652 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
spec 5639 5 1529
spec 5660 1 1529
= 213 338
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 336 5669
imp 5670 89
= 213 1660
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 1659 5676
imp 5677 89
= 1040 302
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 300 5683
imp 5684 89
= 1040 444
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 442 5690
imp 5691 89
imp 5692 89
imp 1878 5693
imp 5694 89
imp 5695 89
imp 5685 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 1563 5704
all 5705
imp 5706 89
imp 5678 5707
imp 5708 89
imp 5709 89
imp 5671 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
spec 3925 112 1529
* 51 112
s 5717
= 330 5718
imp 5719 89
all 5720
imp 5721 89
* 1 5718
+ 5723 51
= 127 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
* 234 378
s 5732
= 160 5733
imp 5734 89
all 5735
imp 5736 89
* 1 5733
+ 5738 17
= 636 5739
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
imp 5737 5744
imp 5745 89
* 436 378
s 5747
= 435 5748
imp 5749 89
all 5750
imp 5751 89
* 1 5748
+ 5753 69
= 636 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
imp 5761 89
imp 1014 5762
imp 5763 89
imp 5764 89
imp 5746 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
imp 640 5773
all 5774
imp 5775 89
imp 5582 5776
imp 5777 89
imp 5778 89
imp 5731 5779
imp 5780 89
spec 5713 17 1529
mp 5731 1529 1529
mp 5582 1529 1529
* 234 636
s 5785
= 160 5786
imp 5787 89
all 5788
imp 5789 89
* 1 5786
+ 5791 17
= 1040 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5790 5797
imp 5798 89
* 436 636
s 5800
= 435 5801
imp 5802 89
all 5803
imp 5804 89
* 1 5801
+ 5806 69
= 1040 5807
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5805 5812
imp 5813 89
imp 5814 89
imp 1878 5815
imp 5816 89
imp 5817 89
imp 5799 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 2436 5826
spec 5827 1 1529
+ 636 1
= 5829 1056
imp 5830 89
all 5831
imp 5832 89
= 160 1040
imp 5834 89
all 5835
imp 5836 89
+ 1040 1
= 5838 5
imp 5839 89
all 5840
imp 5841 89
imp 5842 195
imp 5837 5843
= 346 17
imp 5845 89
all 5846
imp 5847 89
= 346 5
imp 5849 89
all 5850
imp 5851 89
imp 108 5852
imp 5848 5853
all 5854
spec 125 176 1529
spec 5855 378 5856
spec 5844 620 5857
mp 640 5858 1529
spec 102 378 1529
mp 5833 5859 5860
mp 1713 5828 5861
intro 5862
gen 5863
mp 5775 5784 5864
intro 5865
mp 5778 5783 5866
intro 5867
mp 5781 5782 5868
intro 5869
mp 5715 5716 5870
intro 5871
mp 3927 1529 5872
mp 3950 1529 1529
= 2416 5584
imp 5875 89
all 5876
imp 5877 89
+ 5589 213
= 127 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5878 5884
imp 5885 89
* 2417 127
s 5887
= 3074 5888
imp 5889 89
all 5890
imp 5891 89
* 1 5888
+ 5893 378
= 213 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5892 5899
imp 5900 89
= 7 5888
imp 5902 89
all 5903
imp 5904 89
+ 5893 5
= 213 5906
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 5905 5911
imp 5912 89
= 213 1
imp 5913 5914
imp 5901 5915
* 2451 213
s 5917
= 160 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 17
= 378 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
= 7 5918
imp 5932 89
all 5933
imp 5934 89
+ 5923 5
= 378 5936
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 5935 5941
imp 5942 89
imp 5943 104
imp 5931 5944
all 5945
= 7 5733
imp 5947 89
all 5948
imp 5949 89
+ 5738 5
= 636 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 104
imp 5746 5959
all 5960
all 5961
= 1040 314
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 313 5967
imp 5968 89
imp 5969 104
imp 5685 5970
all 5971
all 5972
all 5973
spec 327 112 1529
spec 5974 17 5975
spec 5962 214 5976
spec 5946 127 5977
spec 5916 59 5978
mp 5886 5979 1529
mp 5597 5980 1529
mp 2404 5874 5981
intro 5982
mp 5558 5873 5983
intro 5984
mp 5561 5664 5985
intro 5986
mp 5662 5663 5987
intro 5988
intro 5989
mp 5597 1529 1529
intro 5991
intro 5992
mp 5599 1529 5993
intro 5994
dne 5995
mp 5597 5990 5996
intro 5997
intro 5874
intro 5999
mp 5599 1529 6000
intro 6001
dne 6002
mp 3950 5998 6003
intro 6004
mp 5600 1529 1529
intro 6006
intro 6007
mp 5602 1529 6008
intro 6009
dne 6010
mp 5600 6005 6011
intro 6012
intro 5784
intro 6014
mp 5602 1529 6015
intro 6016
dne 6017
mp 5582 6013 6018
intro 6019
mp 5603 6020 1529
mp 5641 1529 6021
intro 6022
gen 6023
mp 5605 1529 6024
intro 6025
dne 6026
mp 5628 1529 6027
intro 6028
gen 6029
mp 5608 5615 6030
intro 6031
dne 6032
intro 6033
mp 960 1529 1529
intro 6035
intro 6036
mp 962 1529 6037
intro 6038
dne 6039
mp 960 6034 6040
intro 6041
mp 523 1529 1529
intro 6043
intro 6044
mp 962 1529 6045
intro 6046
dne 6047
mp 523 6042 6048
intro 6049
mp 963 1529 1529
intro 6051
intro 6052
mp 965 1529 6053
intro 6054
dne 6055
mp 963 6050 6056
intro 6057
mp 345 1529 1529
intro 6059
intro 6060
mp 965 1529 6061
intro 6062
dne 6063
mp 345 6058 6064
intro 6065
mp 966 6066 1529
mp 5567 1529 6067
intro 6068
gen 6069
mp 968 1529 6070
intro 6071
dne 6072
mp 5556 1529 6073
intro 6074
gen 6075
mp 971 1529 6076
intro 6077
dne 6078
intro 6079
gen 6080
gen 6081
gen 6082
gen 6083
gen 6084
mp 1099 5555 6085
intro 6086
= 5 51
= 17 51
* 51 17
s 6090
= 212 6091
imp 6092 89
all 6093
imp 6094 89
* 1 6091
+ 6096 127
= 112 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6095 6102
imp 6103 89
= 7 6091
imp 6105 89
all 6106
imp 6107 89
+ 6096 5
= 112 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 3250
imp 6104 6117
= 160 5718
imp 6119 89
all 6120
imp 6121 89
+ 5723 17
= 127 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6122 6128
imp 6129 89
= 7 5718
imp 6131 89
all 6132
imp 6133 89
+ 5723 5
= 127 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 104
imp 6130 6143
all 6144
= 378 302
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
imp 300 6150
imp 6151 89
= 378 314
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
imp 313 6157
imp 6158 89
imp 6159 104
imp 6152 6160
all 6161
all 6162
all 6163
spec 327 5 1529
spec 6164 1 6165
spec 325 0 6166
spec 6145 17 6167
spec 6118 51 6168
mp 358 6169 1529
mp 345 6170 1529
intro 6171
mp 889 1529 1529
intro 6173
intro 6174
mp 891 1529 6175
intro 6176
dne 6177
mp 889 6172 6178
intro 6179
mp 358 1529 1529
intro 6181
intro 6182
mp 891 1529 6183
intro 6184
dne 6185
mp 358 6180 6186
intro 6187
mp 892 1529 1529
intro 6189
intro 6190
mp 894 1529 6191
intro 6192
dne 6193
mp 892 6188 6194
intro 6195
mp 894 1529 6061
intro 6197
dne 6198
mp 345 6196 6199
intro 6200
mp 895 6201 1529
mp 6089 1529 6202
intro 6203
gen 6204
mp 897 1529 6205
intro 6206
dne 6207
mp 6088 1529 6208
intro 6209
gen 6210
mp 900 1529 6211
intro 6212
dne 6213
intro 6214
gen 6215
gen 6216
gen 6217
gen 6218
mp 906 6087 6219
intro 6220
imp 1693 89
imp 1903 2405
imp 6223 89
imp 6224 89
imp 1839 6225
imp 6226 89
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 1903 5598
imp 6234 89
imp 6235 89
imp 5582 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
all 6242
spec 606 112 1529
mp 5612 6244 5614
imp 2403 5617
imp 6246 89
imp 6247 89
imp 2339 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 2658 5630
imp 6257 89
imp 6258 89
imp 2594 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 3215 2328
imp 6268 89
imp 6269 89
imp 345 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 2403 5654
imp 6279 89
imp 6280 89
imp 6278 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
spec 6265 5 1529
spec 6284 1 1529
imp 1630 5693
imp 6289 89
imp 6290 89
imp 5685 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
all 6297
imp 6298 89
imp 1563 6299
all 6300
imp 6301 89
imp 5678 6302
imp 6303 89
imp 6304 89
imp 5671 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
spec 1837 112 1529
imp 708 5762
imp 6312 89
imp 6313 89
imp 5746 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
all 6320
imp 6321 89
imp 640 6322
all 6323
imp 6324 89
imp 5582 6325
imp 6326 89
imp 6327 89
imp 5731 6328
imp 6329 89
spec 6308 17 1529
imp 1630 5815
imp 6332 89
imp 6333 89
imp 5799 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 2436 6342
spec 6343 1 1529
mp 1713 6344 5861
intro 6345
gen 6346
mp 6324 5784 6347
intro 6348
mp 6327 5783 6349
intro 6350
mp 6330 6331 6351
intro 6352
mp 6310 6311 6353
intro 6354
mp 1839 1529 6355
mp 1903 1529 1529
mp 2404 6357 5981
intro 6358
mp 6224 6356 6359
intro 6360
mp 6227 6288 6361
intro 6362
mp 6286 6287 6363
intro 6364
intro 6365
mp 6234 1529 5993
intro 6367
dne 6368
mp 5597 6366 6369
intro 6370
intro 6357
intro 6372
mp 6234 1529 6373
intro 6374
dne 6375
mp 1903 6371 6376
intro 6377
mp 6235 1529 1529
intro 6379
intro 6380
mp 6237 1529 6381
intro 6382
dne 6383
mp 6235 6378 6384
intro 6385
mp 6237 1529 6015
intro 6387
dne 6388
mp 5582 6386 6389
intro 6390
mp 6238 6391 1529
mp 6267 1529 6392
intro 6393
gen 6394
mp 6240 1529 6395
intro 6396
dne 6397
mp 6256 1529 6398
intro 6399
gen 6400
mp 6243 6245 6401
intro 6402
dne 6403
intro 6404
mp 607 1529 1529
intro 6406
intro 6407
mp 609 1529 6408
intro 6409
dne 6410
mp 607 6405 6411
intro 6412
mp 609 1529 6045
intro 6414
dne 6415
mp 523 6413 6416
intro 6417
mp 610 1529 1529
intro 6419
intro 6420
mp 612 1529 6421
intro 6422
dne 6423
mp 610 6418 6424
intro 6425
mp 612 1529 6061
intro 6427
dne 6428
mp 345 6426 6429
intro 6430
mp 613 6431 1529
mp 6233 1529 6432
intro 6433
gen 6434
mp 615 1529 6435
intro 6436
dne 6437
mp 6222 1529 6438
intro 6439
gen 6440
mp 618 1529 6441
intro 6442
dne 6443
intro 6444
gen 6445
gen 6446
gen 6447
gen 6448
mp 833 6221 6449
intro 6450
mp 490 1529 1529
intro 6452
intro 6453
mp 492 1529 6454
intro 6455
dne 6456
mp 490 6172 6457
intro 6458
mp 492 1529 6183
intro 6460
dne 6461
mp 358 6459 6462
intro 6463
mp 493 1529 1529
intro 6465
intro 6466
mp 495 1529 6467
intro 6468
dne 6469
mp 493 6464 6470
intro 6471
mp 495 1529 6061
intro 6473
dne 6474
mp 345 6472 6475
intro 6476
mp 496 6477 1529
mp 6089 1529 6478
intro 6479
gen 6480
mp 498 1529 6481
intro 6482
dne 6483
mp 6088 1529 6484
intro 6485
gen 6486
mp 501 1529 6487
intro 6488
dne 6489
intro 6490
gen 6491
gen 6492
gen 6493
mp 507 6451 6494
intro 6495
* 296 1
+ 6497 5
= 6498 213
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
imp 313 6503
imp 6504 89
+ 6497 17
= 6506 213
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 300 6511
imp 6512 89
* 211 213
s 6514
= 346 6515
imp 6516 89
all 6517
imp 6518 89
* 6515 1
+ 6520 112
= 6521 378
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
imp 6519 6526
imp 6527 89
= 7 6515
imp 6529 89
all 6530
imp 6531 89
+ 6520 5
= 6533 378
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 1435
imp 6528 6541
* 214 378
s 6543
= 160 6544
imp 6545 89
all 6546
imp 6547 89
* 6544 1
+ 6549 17
= 6550 636
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 6548 6555
imp 6556 89
= 7 6544
imp 6558 89
all 6559
imp 6560 89
+ 6549 5
= 6562 636
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6561 6567
imp 6568 89
imp 6569 104
imp 6557 6570
all 6571
= 240 1040
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 238 6577
imp 6578 89
= 252 1040
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 251 6584
imp 6585 89
imp 6586 104
imp 6579 6587
all 6588
all 6589
spec 264 127 1529
spec 6590 266 6591
spec 6572 5 6592
spec 6542 1 6593
* 1 6515
+ 6595 5
= 378 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6532 6601
imp 6602 89
imp 6603 6540
* 159 378
s 6605
= 7 6606
imp 6607 89
all 6608
imp 6609 89
* 1 6606
+ 6611 5
= 636 6612
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
imp 6610 6617
imp 6618 89
* 6606 1
+ 6620 5
= 6621 636
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6610 6626
imp 6627 89
imp 6619 6628
all 6629
= 1040 273
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 271 6635
imp 6636 89
= 282 1040
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 271 6642
imp 6643 89
imp 6637 6644
all 6645
all 6646
spec 293 127 1529
spec 6647 112 6648
spec 6630 17 6649
spec 6604 5 6650
mp 309 6651 1529
mp 6513 6594 6652
spec 6604 1 6650
mp 321 6654 1529
mp 6505 6653 6655
intro 6656
intro 6657
gen 6658
gen 6659
gen 6660
gen 6661
gen 6662
mp 328 6496 6663
intro 6664
mp 271 1529 1529
intro 6666
intro 6667
mp 279 1529 6668
intro 6669
dne 6670
mp 271 1529 6671
mp 277 1529 1529
intro 6673
intro 6674
mp 279 1529 6675
intro 6676
dne 6677
spec 6508 1 1529
* 296 5
+ 6680 17
= 6681 1
subst 3067 127 273 1529 3069
= 6681 42
= 6497 301
spec 66 267 1529
spec 6685 1 6686
refl 282
law 6688
subst 6684 281 272 6687 6689
subst 6682 273 127 6683 6690
mp 283 6679 6691
intro 6692
mp 6510 1529 6693
intro 6694
gen 6695
mp 276 6678 6696
intro 6697
dne 6698
mp 286 6672 6699
intro 6700
intro 6701
gen 6702
gen 6703
gen 6704
gen 6705
mp 294 6665 6706
intro 6707
imp 224 89
all 6709
+ 219 17
= 220 6711
= 4818 1145
imp 6713 3061
= 4836 13
= 213 5
imp 6715 6716
all 6717
spec 46 112 1529
spec 6718 17 6719
spec 6714 219 6720
* 214 17
+ 6722 127
= 6723 1
* 214 1
+ 6725 112
+ 6722 112
= 6726 6727
= 1 17
= 8 112
imp 6730 89
all 6731
imp 6732 89
imp 6733 1435
imp 121 6734
spec 202 5 1529
spec 6735 1 6736
= 346 214
imp 6738 89
all 6739
imp 6740 89
= 212 620
imp 6742 89
all 6743
imp 6744 89
+ 363 112
= 6746 378
+ 6725 127
= 6748 378
imp 6749 187
imp 6747 6750
imp 6745 6751
= 2416 1056
imp 6753 89
all 6754
imp 6755 89
+ 621 127
= 6757 636
* 620 1
+ 6759 213
= 6760 636
imp 6761 187
imp 6758 6762
imp 6756 6763
all 6764
= 3074 1728
imp 6766 89
all 6767
imp 6768 89
+ 1545 213
= 6770 1040
* 1056 1
+ 6772 17
= 6773 1040
imp 6774 187
imp 6771 6775
imp 6769 6776
all 6777
all 6778
= 212 850
imp 6780 89
all 6781
imp 6782 89
+ 1729 112
= 6784 849
* 1728 1
+ 6786 17
= 6787 849
imp 6788 187
imp 6785 6789
imp 6783 6790
all 6791
all 6792
all 6793
= 220 400
= 223 400
imp 6796 187
imp 6795 6797
imp 218 6798
all 6799
all 6800
all 6801
all 6802
spec 232 213 1529
spec 6803 127 6804
spec 6794 17 6805
spec 6779 112 6806
spec 6765 1 6807
spec 6752 5 6808
mp 6741 6809 1529
mp 224 6810 1529
mp 221 6811 1529
mp 108 6737 6812
= 2416 620
imp 6814 89
all 6815
imp 6816 89
= 6723 378
= 6726 378
imp 6819 6733
imp 6818 6820
imp 6817 6821
= 3074 1056
imp 6823 89
all 6824
imp 6825 89
+ 621 213
= 6827 636
+ 6759 127
= 6829 636
imp 6830 187
imp 6828 6831
imp 6826 6832
all 6833
= 3098 1728
imp 6835 89
all 6836
imp 6837 89
+ 1545 378
= 6839 1040
imp 6840 6775
imp 6838 6841
all 6842
all 6843
spec 6794 112 6805
spec 6844 17 6845
spec 6834 5 6846
spec 6822 1 6847
mp 218 6848 1529
mp 221 6849 1529
mp 224 6850 1529
mp 187 6813 6851
refl 5
law 6853
subst 6729 5 1 6852 6854
subst 1436 1 5 6855 1535
refl 6711
law 6857
subst 6728 5 1 6856 6858
= 1 6746
refl 223
law 6861
subst 6860 223 213 1529 6862
subst 3063 223 6711 6859 6863
subst 6724 213 6711 6864 1529
mp 6712 6721 6865
mp 2306 1529 6866
intro 6867
gen 6868
mp 6710 1529 6869
intro 6870
dne 6871
mp 37 1529 6872
intro 6873
gen 6874
mp 243 1529 6875
intro 6876
dne 6877
intro 6878
mp 256 1529 1529
intro 6880
intro 6881
mp 258 1529 6882
intro 6883
dne 6884
mp 256 6879 6885
intro 6886
mp 251 1529 1529
intro 6888
intro 6889
mp 258 1529 6890
intro 6891
dne 6892
mp 251 6887 6893
intro 6894
mp 259 6895 1529
intro 6896
mp 244 1529 1529
intro 6898
intro 6899
mp 246 1529 6900
intro 6901
dne 6902
mp 244 6897 6903
intro 6904
mp 238 1529 1529
intro 6906
intro 6907
mp 246 1529 6908
intro 6909
dne 6910
mp 238 6905 6911
intro 6912
mp 247 6913 1529
intro 6914
intro 6915
gen 6916
gen 6917
gen 6918
gen 6919
mp 265 6708 6920
intro 6921
s 6723
+ 6923 1
= 6924 6723
imp 6925 89
all 6926
imp 6927 89
spec 172 220 1529
+ 6746 1
= 6930 6723
imp 6931 89
all 6932
imp 6933 89
= 6924 6746
imp 6935 89
all 6936
imp 6937 89
+ 5568 213
s 6939
+ 6940 1
* 620 17
+ 6942 127
= 6941 6943
imp 6944 89
all 6945
imp 6946 89
+ 6943 1
= 6948 5
imp 6949 89
all 6950
imp 6951 89
= 6941 5
imp 6953 89
all 6954
imp 6955 89
imp 6952 6956
imp 6947 6957
* 1056 127
+ 6959 378
s 6960
+ 6961 1
= 6962 17
imp 6963 89
all 6964
imp 6965 89
= 6962 5
imp 6967 89
all 6968
imp 6969 89
imp 108 6970
imp 6966 6971
all 6972
s 220
spec 125 6974 1529
spec 6973 223 6975
spec 6958 220 6976
+ 6722 214
+ 6978 1
= 6979 6746
imp 6980 89
all 6981
imp 6982 89
= 6924 6978
imp 6984 89
all 6985
imp 6986 89
+ 5568 620
= 6941 6988
imp 6989 89
all 6990
imp 6991 89
+ 6988 1
= 6993 5
imp 6994 89
all 6995
imp 6996 89
imp 6997 6956
imp 6992 6998
+ 219 211
spec 6973 7000 6975
spec 6999 223 7001
+ 6722 211
+ 7003 1
= 7004 6978
imp 7005 89
all 7006
imp 7007 89
= 6924 7003
imp 7009 89
all 7010
imp 7011 89
+ 5568 214
= 6941 7013
imp 7014 89
all 7015
imp 7016 89
+ 7013 1
= 7018 5
imp 7019 89
all 7020
imp 7021 89
imp 7022 6956
imp 7017 7023
+ 219 234
spec 6973 7025 6975
spec 7024 7000 7026
= 6974 7025
= 6923 1
imp 7029 6956
spec 110 6974 1529
spec 7030 7025 7031
= 1 7003
addS 219 112
law 7034
refl 7025
law 7036
subst 7033 7025 6974 7035 7037
mp 7028 7032 7038
mp 7012 7027 7039
+ 6722 1
= 7041 6722
imp 7042 89
all 7043
imp 7044 89
+ 5568 1
= 7046 5568
imp 7047 89
all 7048
imp 7049 89
= 2416 5
imp 7051 89
all 7052
imp 7053 89
+ 5568 5
= 7018 7055
imp 7056 89
all 7057
imp 7058 89
imp 7054 7059
imp 7050 7060
+ 6959 1
= 7062 6959
imp 7063 89
all 7064
imp 7065 89
+ 6959 17
+ 7067 1
+ 6959 5
= 7068 7069
imp 7070 89
all 7071
imp 7072 89
imp 108 7073
imp 7066 7074
all 7075
* 1728 213
+ 7077 1
= 7078 112
imp 7079 89
all 7080
imp 7081 89
+ 7077 17
+ 7083 1
= 7084 135
imp 7085 89
all 7086
imp 7087 89
imp 108 7088
imp 7082 7089
all 7090
all 7091
spec 144 219 1529
spec 7092 219 7093
spec 7076 234 7094
spec 7061 211 7095
spec 92 219 1529
mp 7045 7096 7097
mp 218 7098 1529
mp 7008 7040 7099
mp 6987 7002 7100
+ 363 1
= 7102 6746
imp 7103 89
all 7104
imp 7105 89
= 6979 363
imp 7107 89
all 7108
imp 7109 89
= 6993 6942
imp 7111 89
all 7112
imp 7113 89
+ 6942 1
= 7115 5
imp 7116 89
all 7117
imp 7118 89
imp 7119 6997
imp 7114 7120
+ 6959 1056
+ 7122 1
= 7123 17
imp 7124 89
all 7125
imp 7126 89
= 7123 5
imp 7128 89
all 7129
imp 7130 89
imp 108 7131
imp 7127 7132
all 7133
spec 125 7000 1529
spec 7134 222 7135
spec 7121 223 7136
* 214 159
+ 7138 1
= 7139 363
imp 7140 89
all 7141
imp 7142 89
= 6979 7138
imp 7144 89
all 7145
imp 7146 89
* 620 234
= 6993 7148
imp 7149 89
all 7150
imp 7151 89
+ 7148 1
= 7153 5
imp 7154 89
all 7155
imp 7156 89
imp 7157 6997
imp 7152 7158
* 211 6
spec 7134 7160 7135
spec 7159 222 7161
= 7000 7160
= 6978 1
imp 7164 6997
spec 110 7000 1529
spec 7165 7160 7166
= 1 7138
mulS 211 5
law 7169
refl 7160
law 7171
subst 7168 7160 7000 7170 7172
mp 7163 7167 7173
mp 7147 7162 7174
= 2416 214
imp 7176 89
all 7177
imp 7178 89
= 3074 620
imp 7180 89
all 7181
imp 7182 89
= 7153 621
imp 7184 89
all 7185
imp 7186 89
imp 5852 7187
imp 7183 7188
= 3098 1056
imp 7190 89
all 7191
imp 7192 89
* 1056 17
+ 7194 1
= 7195 1545
imp 7196 89
all 7197
imp 7198 89
imp 108 7199
imp 7193 7200
all 7201
+ 1728 1
= 7203 112
imp 7204 89
all 7205
imp 7206 89
* 1728 17
+ 7208 1
= 7209 148
imp 7210 89
all 7211
imp 7212 89
imp 108 7213
imp 7207 7214
all 7215
all 7216
spec 157 211 1529
spec 7217 211 7218
spec 7202 6 7219
spec 7189 1 7220
spec 92 211 1529
mp 7179 7221 7222
mp 195 7223 1529
mp 7143 7175 7224
mp 7110 7137 7225
= 223 223
spec 7104 17 1529
mp 7227 7228 6862
intro 7229
mp 7106 7226 7230
mp 6983 7101 7231
mp 6938 6977 7232
= 223 220
= 6746 1
imp 7235 6952
spec 110 223 1529
spec 7236 220 7237
= 1 6723
refl 220
law 7240
subst 7239 220 213 1529 7241
subst 7235 213 220 7242 1529
mp 7234 7238 7243
mp 6934 7233 7244
mp 6928 6929 7245
intro 7246
imp 187 89
spec 209 1 1529
spec 208 5 7249
mp 7248 7250 1529
mp 195 7247 7251
intro 7252
dne 7253
intro 7254
intro 7255
intro 7256
gen 7257
gen 7258
gen 7259
gen 7260
gen 7261
gen 7262
mp 233 6922 7263
intro 7264
imp 1436 89
spec 198 1 1529
spec 197 5 7267
imp 121 89
imp 7269 6733
spec 189 5 1529
spec 7270 1 7271
mp 183 7272 1529
mp 187 7268 7273
imp 1435 121
spec 110 5 1529
spec 7275 1 7276
subst 1436 1 5 1529 1535
mp 104 7277 7278
mp 108 1529 7279
intro 7280
mp 7266 7274 7281
intro 7282
gen 7283
gen 7284
mp 210 7265 7285
intro 7286
= 160 17
imp 7288 89
all 7289
imp 7290 89
spec 172 5 1529
= 212 17
imp 7293 89
all 7294
imp 7295 89
= 212 5
imp 7297 89
all 7298
imp 7299 89
imp 108 7300
imp 7296 7301
all 7302
spec 125 6 1529
spec 7303 1 7304
spec 5854 5 7305
imp 1435 89
imp 7307 5852
imp 121 7308
spec 198 5 1529
spec 7309 1 7310
mp 108 7311 1529
mp 191 7312 1529
mp 195 7306 7313
mp 187 7314 1529
mp 7291 7292 7315
intro 7316
dne 7317
intro 7318
intro 7319
gen 7320
gen 7321
mp 203 7287 7322
intro 7323
spec 181 1 1529
mp 175 7325 1529
= 212 112
imp 7327 89
all 7328
imp 7329 89
spec 7328 1 1529
+ 211 5
= 7332 1
= 1 133
refl 135
law 7335
subst 7334 135 17 1529 7336
subst 3203 17 135 7337 3529
= 7332 128
subst 6729 5 176 1529 6854
+ 51 1145
+ 112 176
+ 127 6
= 1 7343
= 7343 1
+ 51 1
+ 112 7346
+ 51 5
+ 127 7348
= 7349 1
+ 51 113
+ 51 5135
= 7352 7346
= 128 4818
spec 15 112 1529
spec 7354 1 7355
refl 7351
law 7357
subst 7353 113 1145 7356 7358
+ 127 7346
+ 51 128
= 7360 7361
+ 213 8
+ 5 5138
= 7363 7364
all 7365
spec 34 112 1529
spec 7366 51 7367
spec 7362 1 7368
subst 7350 7351 7341 7359 7369
= 7343 128
= 6 1
+ 1 51
spec 15 1 1529
spec 14 51 7374
+ 5 51
= 1 7376
= 7376 1
+ 1 0
s 7379
+ 5 0
s 7381
= 7382 176
add0 1
law 7384
refl 7380
law 7386
subst 7383 7379 1 7385 7387
addS 1 0
law 7389
subst 7378 7380 176 7388 7390
refl 7373
law 7392
subst 7377 7373 176 7391 7393
subst 7372 7373 7346 7375 7394
refl 7342
law 7396
subst 7371 176 7346 7395 7397
subst 7345 7347 7341 7370 7398
subst 7344 7342 7341 7399 7397
+ 51 112
+ 7401 1
+ 51 127
+ 7403 5
= 7404 1
+ 7403 1
= 7406 7361
+ 7348 1
+ 51 8
= 7408 7409
all 7410
spec 23 51 1529
spec 7411 112 7412
spec 7407 1 7413
subst 7405 7351 7341 7359 7414
= 7332 13
= 211 1
+ 112 51
spec 7354 51 7355
+ 127 51
= 1 7420
= 7420 1
+ 112 0
s 7423
+ 127 0
s 7425
= 7426 176
add0 112
law 7428
refl 7424
law 7430
subst 7427 7423 112 7429 7431
addS 112 0
law 7433
subst 7422 7424 234 7432 7434
refl 7418
law 7436
subst 7421 7418 234 7435 7437
subst 7417 7418 7401 7419 7438
refl 346
law 7440
subst 7416 234 7401 7439 7441
subst 7333 7402 7341 7415 7442
subst 7333 7341 7342 7400 7443
subst 7339 176 5 7340 7444
subst 7333 135 17 7338 7445
mp 5845 7331 7446
intro 7447
mp 7330 1529 7448
intro 7449
gen 7450
mp 179 7326 7451
intro 7452
dne 7453
mp 5848 1529 7454
intro 7455
= 112 113
subst 1436 1 0 1529 1535
= 1 7423
+ 17 0
add0 17
law 7461
refl 7460
law 7463
subst 7459 7460 17 7462 7464
subst 7457 0 1 7458 7465
subst 3250 25 5 1529 7466
mp 37 1529 7467
intro 7468
dne 7469
mp 5848 1529 7470
intro 7471
mp 175 7456 7472
intro 7473
dne 7474
mp 5848 1529 7475
intro 7476
gen 7477
mp 107 1529 7478
intro 7479
dne 7480
intro 7481
intro 7482
gen 7483
gen 7484
mp 199 7324 7485
intro 7486
imp 195 89
= 8 159
imp 7489 89
all 7490
imp 7491 89
imp 7488 7492
all 7493
imp 189 7494
all 7495
imp 97 89
= 8 0
imp 7498 89
all 7499
imp 7500 89
imp 7497 7501
all 7502
ind 189
spec 97 1 1529
mp 97 1529 7505
intro 7506
dne 7507
intro 7508
gen 7509
mp 7503 7504 7510
= 25 234
imp 7512 89
all 7513
imp 7514 89
= 8 211
imp 7516 89
all 7517
imp 7518 89
spec 166 1 1529
spec 165 17 7520
imp 5469 89
imp 7522 5473
spec 7523 1 1529
= 212 6
imp 7525 89
all 7526
imp 7527 89
imp 5469 7528
spec 166 17 1529
spec 7529 1 7530
mp 121 7531 1529
subst 7300 176 5 7340 7532
mp 5848 1529 7533
intro 7534
mp 7269 7524 7535
mp 6733 7521 7536
subst 7519 176 5 7340 7537
mp 7515 1529 7538
intro 7539
gen 7540
mp 179 7326 7541
intro 7542
dne 7543
mp 7492 1529 7544
intro 7545
= 8 234
imp 7547 89
all 7548
imp 7549 89
spec 97 6 1529
subst 7550 0 1 7458 7551
mp 7492 1529 7552
intro 7553
mp 175 7546 7554
intro 7555
dne 7556
intro 7557
gen 7558
intro 7559
gen 7560
mp 7496 7511 7561
mp 190 7487 7562
intro 7563
= 176 0
imp 7565 89
= 6 176
imp 7567 89
all 7568
imp 7569 89
imp 7566 7570
imp 181 7571
all 7572
= 0 0
imp 7574 89
= 0 176
imp 7576 89
all 7577
imp 7578 89
imp 7575 7579
ind 181
refl 0
law 7582
mp 7574 1529 7583
intro 7584
dne 7585
intro 7586
mp 7580 7581 7587
= 176 176
spec 7568 1 1529
refl 176
law 7591
mp 7589 7590 7592
intro 7593
intro 7594
intro 7595
gen 7596
mp 7573 7588 7597
mp 182 7564 7598
intro 7599
nz 1
law 7601
+ 5 176
= 7603 7381
+ 1 6
= 7605 7379
= 6 0
imp 7606 7607
+ 1 159
= 7609 13
= 159 5
imp 7610 7611
all 7612
spec 46 176 1529
spec 7613 0 7614
spec 7608 5 7615
+ 17 6
= 7617 1
+ 159 5
= 7619 1
= 1 7460
add0 5
law 7622
refl 7381
law 7624
subst 7621 7381 5 7623 7625
subst 7620 5 7381 7626 1529
+ 51 13
= 1 7619
+ 51 17
+ 7630 5
= 7631 1
+ 51 18
= 7633 7346
= 25 42
spec 15 5 1529
spec 7635 1 7636
refl 7409
law 7638
subst 7634 8 13 7637 7639
+ 7630 1
+ 51 25
= 7641 7642
spec 7411 5 7412
spec 7643 1 7644
subst 7632 7409 7628 7640 7645
= 7619 13
= 159 1
spec 7635 51 7636
+ 17 51
= 1 7650
= 7650 1
s 7460
= 7653 176
refl 7382
law 7655
subst 7654 7381 5 7623 7656
addS 5 0
law 7658
subst 7652 7382 6 7657 7659
refl 7376
law 7661
subst 7651 7376 6 7660 7662
subst 7648 7376 7348 7649 7663
refl 7
law 7665
subst 7647 6 7348 7664 7666
subst 7620 7408 7628 7646 7667
subst 7629 7 7628 7668 7666
+ 5 7346
+ 17 7348
= 7671 1
+ 17 7346
= 7673 7642
+ 112 8
+ 5 113
= 7675 7676
all 7677
spec 34 5 1529
spec 7678 51 7679
spec 7674 1 7680
subst 7672 7409 7628 7640 7681
= 7617 25
refl 7603
law 7684
subst 7683 176 7346 7395 7685
subst 7618 7670 7628 7682 7686
subst 7618 7628 7 7669 7687
subst 7618 7 7381 7627 7688
mp 7604 7616 7689
mp 7565 7602 7690
mp 89 1529 7691
intro 7692
gen 7693
mp 170 1529 7694
intro 7695
dne 7696
intro 7697
gen 7698
mp 173 7600 7699
intro 7700
= 346 159
imp 7702 89
all 7703
imp 7704 89
spec 7703 1 1529
+ 234 5
= 7707 176
subst 5443 25 5 1529 5445
subst 6729 5 25 7709 6854
= 7707 1
+ 51 42
s 25
s 135
= 1 7714
= 7714 1
+ 42 51
+ 1142 51
= 7718 1
+ 1 7630
= 7670 7409
spec 34 1 1529
spec 33 51 7722
spec 7721 17 7723
+ 1 7650
+ 5 7418
= 7726 8
= 113 1145
spec 15 17 1529
spec 7728 51 7729
refl 7725
law 7731
subst 7727 7650 7630 7730 7732
+ 1142 1
= 7734 7676
spec 23 1 1529
spec 22 17 7736
spec 7735 51 7737
subst 7719 7725 7720 7733 7738
subst 7719 7720 7712 7724 7739
s 42
= 1 7718
+ 42 0
s 7743
+ 1142 0
s 7745
= 7746 176
add0 42
law 7748
refl 7744
law 7750
subst 7747 7743 42 7749 7751
addS 42 0
law 7753
subst 7719 7744 7741 7752 7754
refl 7717
law 7756
subst 7742 7717 7741 7755 7757
= 7714 176
spec 7728 1 7729
refl 7713
law 7761
subst 7759 25 42 7760 7762
subst 7716 7741 7717 7758 7763
subst 7716 7717 7712 7740 7764
subst 7715 7713 7712 7765 7762
+ 7401 5
= 7767 1
+ 51 135
= 7769 7346
refl 7642
law 7771
subst 7770 25 42 7760 7772
= 7402 7351
spec 7411 17 7412
spec 7774 1 7775
subst 7768 7642 7712 7773 7776
= 7707 13
= 234 1
= 1 7418
= 7418 1
= 7424 176
refl 7653
law 7783
subst 7782 7460 17 7462 7784
addS 17 0
law 7786
subst 7781 7653 159 7785 7787
refl 7650
law 7789
subst 7780 7650 159 7788 7790
subst 7779 7650 7630 7730 7791
refl 160
law 7793
subst 7778 159 7630 7792 7794
subst 7711 7641 7712 7777 7795
subst 7711 7712 7713 7766 7796
subst 7708 25 5 7710 7797
mp 161 7706 7798
intro 7799
mp 7705 1529 7800
intro 7801
gen 7802
mp 107 1529 7803
intro 7804
dne 7805
intro 7806
gen 7807
gen 7808
mp 167 7701 7809
intro 7810
* 213 112
+ 7812 1
= 7813 146
imp 7814 89
all 7815
imp 7816 89
* 378 127
+ 7818 1
= 7819 7812
imp 7820 89
all 7821
imp 7822 89
* 5 112
* 127 1
+ 7824 7825
+ 7812 7826
= 7827 146
spec 7821 7826 1529
* 17 127
+ 7830 64
+ 7818 7831
= 7832 3071
+ 378 17
= 1 7834
refl 5132
law 7836
subst 7835 5132 127 1529 7837
subst 3067 127 5132 7838 3069
* 7834 5
+ 7830 7840
+ 7818 7841
* 7834 1
= 7842 7843
subst 3203 17 113 5503 3529
= 7842 1
* 1 213
* 112 213
+ 7824 7848
+ 7847 7849
+ 64 7850
* 5132 113
* 7834 5135
= 1 7853
= 7853 1
* 4833 1145
+ 17 378
* 7857 4815
= 7858 1
+ 64 7824
+ 7847 7848
+ 7860 7861
* 5 17
+ 7863 7830
* 5 378
* 127 378
+ 7865 7866
+ 7864 7867
= 7868 1
+ 7824 7861
+ 64 7870
+ 7830 7867
+ 7863 7872
+ 7863 1
= 7873 7874
+ 7865 1
+ 7830 7876
+ 7830 1
+ 7865 7878
= 7877 7879
+ 7848 8
+ 7848 1
+ 5 7882
= 7881 7883
all 7884
spec 34 7824 1529
spec 7885 7847 7886
spec 7880 7848 7887
refl 7871
law 7889
subst 7875 7870 7850 7888 7890
+ 7864 1
+ 7863 7878
= 7892 7893
* 17 112
+ 7895 5
+ 7896 1
+ 7895 8
= 7897 7898
all 7899
spec 23 64 1529
spec 7900 7824 7901
spec 7894 7861 7902
subst 7869 7871 7851 7891 7903
* 5 1145
* 213 1145
+ 7905 7906
* 17 4815
* 378 4815
+ 7908 7909
= 7910 1
+ 7860 7906
+ 7864 7909
= 7913 7892
= 7909 1
* 213 1
+ 7916 7812
* 378 5
+ 7918 7818
= 7919 1
+ 7847 7812
+ 7865 7818
= 7922 7876
* 378 1
* 1 378
= 7924 7925
spec 66 213 1529
spec 7926 112 7927
refl 7921
law 7929
subst 7923 7812 7848 7928 7930
+ 1 7818
= 7919 7932
spec 7926 1 7927
refl 7917
law 7935
subst 7933 7916 7847 7934 7936
subst 7920 7921 7861 7931 7937
* 378 8
+ 7918 7924
= 7939 7940
* 636 8
* 636 5
* 636 1
+ 7943 7944
= 7942 7945
all 7946
spec 74 213 1529
spec 7947 1 7948
spec 7941 112 7949
subst 7915 7917 7861 7938 7950
refl 7912
law 7952
subst 7914 7906 7861 7951 7953
+ 1 7909
= 7910 7955
= 7908 1
+ 59 7824
+ 69 7830
+ 1 7830
= 7959 7960
* 1 17
= 70 7962
spec 66 5 1529
spec 7963 1 7964
refl 7958
law 7966
subst 7961 59 64 7965 7967
* 112 8
* 112 1
+ 148 7970
= 7969 7971
all 7972
spec 74 5 1529
spec 7973 1 7974
spec 72 112 7975
subst 7957 7958 7860 7968 7976
refl 7907
law 7978
subst 7956 7905 7860 7977 7979
subst 7911 7912 7862 7954 7980
* 7857 1
+ 70 7924
= 7982 7983
* 135 1
+ 7970 59
= 7985 7986
all 7987
spec 80 5 1529
spec 7988 213 7989
spec 7984 1145 7990
subst 7859 7907 7862 7981 7991
subst 7859 7862 7851 7904 7992
* 4833 113
* 7857 5135
= 7995 7982
refl 7994
law 7997
subst 7996 113 1145 7356 7998
* 1 5135
= 7853 8000
+ 1 378
= 5151 8002
spec 15 213 1529
spec 8003 5 8004
refl 7852
law 8006
subst 8001 5132 4833 8005 8007
subst 7855 7994 7856 7999 8008
subst 7855 7856 7851 7993 8009
subst 7854 7852 7851 8010 8007
+ 7847 7824
+ 64 8012
+ 7848 8013
+ 7865 7830
+ 7863 8015
+ 7866 8016
= 8017 1
+ 7848 8012
+ 64 8019
+ 7866 8015
+ 7863 8021
= 8022 7874
= 8021 1
+ 7848 7824
+ 7847 8025
+ 7866 7830
+ 7865 8027
= 8028 7876
+ 7866 1
+ 1 7866
= 8030 8031
spec 15 7848 1529
spec 8032 7824 8033
refl 8026
law 8035
subst 8029 8025 7849 8034 8036
+ 7866 7876
+ 7865 8030
= 8038 8039
* 213 636
+ 8041 8
+ 8041 1
+ 5 8043
= 8042 8044
all 8045
spec 34 7848 1529
spec 8046 7847 8047
spec 8040 7824 8048
subst 8024 8026 7850 8037 8049
refl 8020
law 8051
subst 8023 8019 7850 8050 8052
+ 7866 7874
+ 7863 8030
= 8054 8055
spec 8046 64 8047
spec 8056 8012 8057
subst 8018 8020 7851 8053 8058
* 5132 1
+ 7824 8060
+ 7848 8061
+ 7866 7841
= 8063 8030
= 7841 1
+ 64 7847
+ 7824 8066
+ 7863 7865
+ 7830 8068
= 8069 1
+ 7824 7847
+ 64 8071
+ 7830 7865
+ 7863 8073
= 8074 7874
= 7878 7960
spec 15 7824 1529
spec 8076 7847 8077
refl 8072
law 8079
subst 8075 8071 8012 8078 8080
+ 7830 7874
= 8082 7893
spec 7885 64 7886
spec 8083 7847 8084
subst 8070 8072 8013 8081 8085
= 7841 7878
= 7840 1
* 4833 1
* 7857 5
= 8090 1
+ 59 7916
+ 69 7918
= 8093 1
+ 64 7916
+ 7863 7918
= 8096 7874
refl 8095
law 8098
subst 8097 7916 7847 7934 8099
+ 1 7918
= 8093 8101
refl 8092
law 8103
subst 8102 59 64 7965 8104
subst 8094 8095 8066 8100 8105
spec 7984 1 7990
subst 8091 8092 8066 8106 8107
= 7840 64
refl 8060
law 8110
subst 8109 5132 4833 8005 8111
subst 8088 8089 8066 8108 8112
refl 8061
law 8114
subst 8087 8060 8066 8113 8115
subst 8065 8067 8013 8086 8116
refl 8062
law 8118
subst 8064 8061 8013 8117 8119
+ 1 7841
= 7842 8121
+ 7812 8061
refl 8123
law 8124
subst 8122 7812 7848 7928 8125
subst 7846 8062 8014 8120 8126
subst 7846 8014 7851 8059 8127
subst 7846 7851 7852 8011 8128
subst 7844 113 17 7845 8129
subst 7833 5132 127 7839 8130
mp 7828 7829 8131
intro 8132
mp 7823 1529 8133
intro 8134
gen 8135
mp 116 1529 8136
intro 8137
dne 8138
mp 7817 1529 8139
intro 8140
gen 8141
mp 131 1529 8142
intro 8143
dne 8144
intro 8145
intro 8146
gen 8147
gen 8148
gen 8149
gen 8150
mp 158 7811 8151
intro 8152
+ 213 112
+ 8154 1
= 8155 133
imp 8156 89
all 8157
imp 8158 89
+ 378 127
+ 8160 1
= 8161 8154
imp 8162 89
all 8163
imp 8164 89
+ 8154 8
= 8166 133
spec 8163 8 1529
+ 8160 18
= 8169 1145
+ 7834 1
= 8169 8171
= 8169 1
+ 5 5116
+ 1 8174
+ 5132 113
+ 7834 5135
= 1 8177
= 8177 1
+ 4833 1145
+ 7857 4815
= 8181 1
+ 1 5116
+ 5 8183
spec 7678 1 7679
spec 32 5116 8185
+ 213 1145
+ 5 8187
+ 378 4815
+ 17 8189
= 8190 25
= 8189 1
+ 1 8154
+ 5 8160
= 8194 8
spec 8003 112 8004
refl 8193
law 8197
subst 8195 8154 5116 8196 8198
+ 378 8
+ 5 5151
= 8200 8201
+ 636 8
+ 5 5829
= 8203 8204
all 8205
spec 34 213 1529
spec 8206 1 8207
spec 8202 112 8208
subst 8192 8193 8183 8199 8209
refl 8188
law 8211
subst 8191 8187 8183 8210 8212
+ 7857 1
+ 17 5151
= 8214 8215
+ 135 1
= 8217 7675
all 8218
spec 23 5 1529
spec 8219 213 8220
spec 8216 1145 8221
subst 8182 8188 8184 8213 8222
subst 8182 8184 8175 8186 8223
+ 4833 113
+ 7857 5135
= 8226 8214
refl 8225
law 8228
subst 8227 113 1145 7356 8229
+ 1 5135
= 8177 8231
refl 8176
law 8233
subst 8232 5132 4833 8005 8234
subst 8179 8225 8180 8230 8235
subst 8179 8180 8175 8224 8236
subst 8178 8176 8175 8237 8234
+ 5116 13
+ 5122 417
= 8240 1
+ 1 4833
+ 112 8242
+ 5 7857
+ 127 8244
= 8245 1
+ 112 4833
+ 1 8247
+ 127 7857
+ 5 8249
= 8250 8
+ 127 25
+ 17 128
= 8252 8253
spec 7366 5 7367
spec 8254 213 8255
refl 8248
law 8257
subst 8251 8247 8174 8256 8258
+ 127 8
+ 5 128
= 8260 8261
spec 7366 1 7367
spec 8262 4833 8263
subst 8246 8248 8175 8259 8264
+ 213 13
+ 112 8266
+ 378 417
+ 127 8268
= 8269 128
= 8268 1
+ 1 5132
+ 5 7834
= 8273 8
refl 8272
law 8275
subst 8274 5132 4833 8005 8276
spec 8202 5 8208
subst 8271 8272 8242 8277 8278
refl 8267
law 8280
subst 8270 8266 8242 8279 8281
+ 5122 1
+ 127 5151
= 8283 8284
+ 5132 1
= 8286 7363
all 8287
spec 23 112 1529
spec 8288 213 8289
spec 8285 13 8290
subst 8241 8267 8243 8282 8291
subst 8241 8243 8175 8265 8292
+ 5116 8
+ 5122 18
= 8295 8283
refl 8294
law 8297
subst 8296 8 13 7637 8298
+ 1 18
= 8169 8300
refl 8166
law 8302
subst 8301 8154 5116 8196 8303
subst 8173 8294 8239 8299 8304
subst 8173 8239 8175 8293 8305
subst 8173 8175 8176 8238 8306
subst 8172 113 17 7845 8307
subst 8170 5132 127 7839 8308
mp 8167 8168 8309
intro 8310
mp 8165 1529 8311
intro 8312
gen 8313
mp 116 1529 8314
intro 8315
dne 8316
mp 8159 1529 8317
intro 8318
gen 8319
mp 131 1529 8320
intro 8321
dne 8322
intro 8323
intro 8324
gen 8325
gen 8326
gen 8327
gen 8328
mp 145 8153 8329
intro 8330
= 128 17
imp 8332 89
all 8333
imp 8334 89
= 5138 112
imp 8336 89
all 8337
imp 8338 89
= 8260 17
spec 8337 8 1529
+ 213 18
= 8342 1
= 8342 13
+ 213 17
= 1 8345
refl 5135
law 8347
subst 8346 5135 112 1529 8348
subst 3073 112 5135 8349 3200
+ 1 4815
+ 5135 1
+ 8345 5
= 1 8353
= 8353 1
+ 4815 1
+ 5119 5
= 8357 1
+ 5 4818
spec 32 127 8185
+ 17 5132
= 8361 25
= 5138 4836
spec 15 127 1529
spec 8363 1 8364
refl 8261
law 8366
subst 8362 128 4818 8365 8367
+ 5119 1
+ 17 5138
= 8369 8370
spec 8219 127 8220
spec 8371 1 8372
subst 8358 8261 8359 8368 8373
subst 8358 8359 8351 8360 8374
= 8353 13
spec 8363 5 8364
refl 8352
law 8378
subst 8376 5135 4815 8377 8379
subst 8355 8356 8351 8375 8380
subst 8354 8352 8351 8381 8379
+ 127 13
+ 213 417
= 8384 1
+ 5 8345
= 8386 8
refl 8231
law 8388
subst 8387 5135 4815 8377 8389
all 8202
spec 34 127 1529
spec 8391 1 8392
spec 7365 5 8393
subst 8385 8231 8351 8390 8394
= 8342 5138
refl 8260
law 8397
subst 8396 8 13 7637 8398
subst 8343 8383 8351 8395 8399
subst 8343 8351 8352 8382 8400
subst 8344 5135 112 8350 8401
subst 8343 113 17 7845 8402
mp 8340 8341 8403
intro 8404
mp 8339 1529 8405
intro 8406
gen 8407
mp 116 1529 8408
intro 8409
dne 8410
mp 8335 1529 8411
intro 8412
gen 8413
mp 116 1529 8414
intro 8415
dne 8416
intro 8417
intro 8418
gen 8419
gen 8420
gen 8421
mp 126 8331 8422
intro 8423
= 7381 1
spec 106 0 1529
= 7460 1
subst 8427 5 1 1529 7623
mp 8425 8426 8428
intro 8429
intro 8430
gen 8431
gen 8432
mp 111 8424 8433
intro 8434
= 7373 176
spec 100 51 1529
= 1 6
subst 8438 176 7346 7395 7592
subst 7378 7346 176 8439 7375
mp 8436 8437 8440
intro 8441
gen 8442
mp 103 8435 8443
intro 8444
spec 95 1 1529
spec 3 1 1529
mp 3 8446 8447
intro 8448
gen 8449
mp 98 8445 8450
intro 8451
= 7379 1
spec 90 0 1529
mp 8453 8454 7385
intro 8455
gen 8456
mp 93 8452 8457
intro 8458
* 69 176
* 5 176
* 17 8461
= 8460 8462
imp 84 8463
all 8464
* 59 0
* 1 0
* 5 8467
= 8466 8468
ind 84
* 69 0
= 8471 1
= 0 1
* 5 0
* 17 0
= 8475 70
= 1 8474
mul0 1
law 8478
refl 8467
law 8480
subst 8477 8467 0 8479 8481
refl 8474
law 8483
subst 8476 0 8467 8482 8484
= 1 8475
mul0 5
law 8487
subst 8486 8474 0 8488 8484
subst 8473 8474 8468 8485 8489
mul0 59
law 8491
subst 8472 0 8468 8490 8492
mp 8469 8470 8493
* 3064 6
= 8495 1
+ 82 69
* 3064 5
+ 8498 3064
= 8499 1
+ 83 69
* 112 69
+ 8502 3064
= 8503 1
+ 59 5
* 17 8505
+ 69 17
* 112 8507
= 8508 7970
* 17 6
= 1 8510
mulS 5 1
law 8512
refl 8461
law 8514
subst 8511 8461 8505 8513 8515
refl 8506
law 8517
subst 8509 8505 8461 8516 8518
= 1 8508
+ 69 1
* 112 8521
+ 8502 7970
= 8522 8523
* 127 8
* 127 5
+ 8526 7825
= 8525 8527
all 8528
spec 74 17 1529
spec 8529 59 8530
spec 8524 5 8531
subst 8520 8506 8501 8532 8518
subst 8504 8506 8462 8519 8533
+ 1 3064
= 8499 8535
refl 8497
law 8537
subst 8536 82 83 1529 8538
subst 8500 8501 8462 8534 8539
mulS 69 1
law 8541
subst 8496 8497 8462 8540 8542
intro 8543
gen 8544
mp 8465 8494 8545
gen 8546
gen 8547
mp 87 8459 8548
intro 8549
* 5441 5
= 8551 1
* 1 18
* 5 5441
= 8554 1
+ 7962 64
+ 7824 7863
= 8557 1
+ 70 64
+ 148 7863
+ 148 1
= 8560 8561
spec 66 1 1529
spec 65 5 8563
refl 8559
law 8565
subst 8562 64 59 8564 8566
+ 1 7863
= 8557 8568
spec 65 17 8563
refl 8556
law 8571
subst 8569 7962 70 8570 8572
subst 8558 8559 77 8567 8573
* 5 113
+ 7824 59
= 8575 8576
spec 74 1 1529
spec 73 17 8578
spec 8577 5 8579
subst 8555 8556 77 8574 8580
* 5441 1
* 1 5441
= 8582 8583
spec 66 18 1529
spec 8584 1 8585
subst 8552 8553 77 8581 8586
gen 8587
gen 8588
gen 8589
mp 81 8550 8590
intro 8591
* 17 7603
* 17 176
+ 69 8594
= 8593 8595
imp 72 8596
all 8597
* 5 7379
+ 59 8474
= 8599 8600
ind 72
* 17 7381
= 8603 1
= 69 1
+ 59 0
+ 69 0
= 8607 8521
refl 8606
law 8609
subst 8608 0 8474 8489 8610
= 1 8607
add0 59
law 8613
subst 8612 8606 59 8614 8610
subst 8605 8606 8600 8611 8615
= 8603 70
refl 8599
law 8618
subst 8617 7379 1 7385 8619
subst 8604 59 8600 8616 8620
mp 8601 8602 8621
* 112 7617
= 8623 1
* 17 9
s 18
* 112 8626
= 8627 1
+ 68 17
* 112 18
+ 8630 112
= 8631 1
+ 71 17
+ 3064 148
+ 8634 112
= 8635 1
+ 70 17
+ 69 8637
+ 148 112
+ 3064 8639
+ 3064 1
= 8640 8641
* 112 6
= 1 8643
mulS 17 1
law 8645
refl 8594
law 8647
subst 8644 8594 8637 8646 8648
refl 8638
law 8650
subst 8642 8637 8594 8649 8651
+ 8634 1
+ 3064 8561
= 8653 8654
+ 3065 5
+ 8656 1
+ 3065 8
= 8657 8658
all 8659
spec 23 69 1529
spec 8660 70 8661
spec 8655 17 8662
subst 8636 8638 8595 8652 8663
= 8631 1145
refl 8629
law 8666
subst 8665 68 71 1529 8667
subst 8632 8633 8595 8664 8668
mulS 17 8
law 8670
subst 8628 8629 8595 8669 8671
= 8623 7970
addS 5 1
law 8674
refl 8593
law 8676
subst 8673 7603 9 8675 8677
subst 8624 8625 8595 8672 8678
intro 8679
gen 8680
mp 8598 8622 8681
gen 8682
gen 8683
mp 75 8592 8684
intro 8685
* 176 5
= 8461 8687
imp 65 8688
all 8689
= 8467 48
ind 65
= 8474 1
* 0 5
= 1 8694
spec 49 1 1529
refl 48
law 8697
subst 8695 48 0 8696 8698
subst 8693 0 48 8699 8479
mp 8691 8692 8700
= 8510 1
= 8507 1
+ 64 5
* 6 17
= 1 8705
spec 62 1 1529
spec 61 5 8707
refl 8687
law 8709
subst 8706 8687 8704 8708 8710
= 8507 42
refl 8505
law 8713
subst 8712 59 64 1529 8714
subst 8703 8704 8687 8711 8715
subst 8702 8505 8687 8716 8513
intro 8717
gen 8718
mp 8690 8701 8719
gen 8720
mp 67 8686 8721
intro 8722
* 6 176
+ 8461 176
= 8724 8725
imp 61 8726
all 8727
* 176 0
+ 8467 0
= 8729 8730
ind 61
* 6 0
= 8733 1
+ 8474 0
= 1 8735
add0 8467
law 8737
refl 8730
law 8739
subst 8736 8730 8467 8738 8740
subst 8473 8467 8730 8741 8482
mul0 176
law 8743
subst 8734 0 8730 8742 8744
mp 8731 8732 8745
* 159 6
= 8747 1
+ 58 6
* 159 5
+ 8750 159
= 8751 1
+ 60 6
+ 69 5
+ 8754 159
= 8755 1
+ 60 5
s 8757
+ 8754 17
s 8759
= 8760 1
+ 8505 1
s 8762
+ 8507 5
s 8764
= 8765 1
+ 8505 176
+ 8507 6
= 8768 7605
refl 8767
law 8770
subst 8769 8505 8461 8516 8771
= 1 8768
addS 8505 1
law 8774
subst 8773 8767 8763 8775 8771
subst 8766 8767 8725 8772 8776
= 8760 176
+ 8754 1
+ 8521 5
= 8779 8780
+ 3064 5
+ 8782 1
+ 8641 5
= 8783 8784
all 8785
spec 29 59 1529
spec 8786 1 8787
spec 8781 5 8788
refl 8758
law 8790
subst 8778 8757 8762 8789 8791
subst 8761 8763 8725 8777 8792
addS 60 5
law 8794
subst 8756 8758 8725 8793 8795
= 8751 7609
refl 8749
law 8798
subst 8797 58 60 1529 8799
subst 8752 8753 8725 8796 8800
mulS 6 1
law 8802
subst 8748 8749 8725 8801 8803
intro 8804
gen 8805
mp 8728 8746 8806
gen 8807
mp 63 8723 8808
intro 8809
* 51 176
= 8811 176
imp 56 8812
all 8813
* 51 0
= 8815 0
ind 56
mul0 51
law 8818
mp 8816 8817 8819
* 51 6
= 8821 1
+ 55 51
+ 331 51
= 8824 1
+ 55 0
s 8826
+ 331 0
s 8828
= 8829 1
s 55
= 332 176
refl 8831
law 8833
subst 8832 55 1 1529 8834
= 8829 176
add0 55
law 8837
refl 8827
law 8839
subst 8836 8826 55 8838 8840
subst 8830 8831 176 8835 8841
addS 55 0
law 8843
subst 8825 8827 176 8842 8844
mulS 51 1
law 8846
subst 8822 8823 176 8845 8847
intro 8848
gen 8849
mp 8814 8820 8850
mp 57 8810 8851
intro 8852
* 5 51
= 8854 1
+ 8467 1
+ 8474 5
= 8857 1
= 8857 13
refl 8856
law 8860
subst 8859 8467 0 8479 8861
subst 8858 2 1 8447 8862
mulS 1 0
law 8864
subst 8855 8856 1 8863 8865
gen 8866
mp 54 8853 8867
intro 8868
* 0 176
= 8870 0
imp 49 8871
all 8872
* 0 0
= 8874 0
ind 49
mul0 0
law 8877
mp 8875 8876 8878
* 0 6
= 8880 1
+ 48 0
+ 8694 0
= 8883 1
add0 48
law 8885
subst 8884 48 0 1529 8886
mulS 0 1
law 8888
subst 8881 8882 0 8887 8889
intro 8890
gen 8891
mp 8873 8879 8892
mp 50 8869 8893
intro 8894
= 113 25
imp 8896 2306
= 128 8
= 127 5
imp 8898 8899
all 8900
spec 40 17 1529
spec 8901 5 8902
spec 8897 1 8903
spec 14 5 7374
subst 1143 13 8 8905 1529
subst 5455 42 8 8906 7760
mp 36 8904 8907
intro 8908
gen 8909
gen 8910
gen 8911
mp 47 8895 8912
intro 8913
+ 17 176
= 8915 7603
imp 8916 37
imp 38 8917
all 8918
= 7381 7379
imp 8920 104
ind 38
subst 8427 7379 1 7385 1529
subst 1435 7381 1 8923 7626
intro 8924
mp 8921 8922 8925
= 7713 9
inj 25 8
law 8928
+ 112 6
= 8930 1
subst 8931 7603 9 8675 1529
= 1 8930
addS 17 1
law 8934
refl 8915
law 8936
subst 8933 8915 7713 8935 8937
subst 7716 8915 9 8932 8938
mp 8927 8929 8939
mp 36 1529 8940
intro 8941
intro 8942
gen 8943
mp 8919 8926 8944
gen 8945
gen 8946
mp 41 8914 8947
intro 8948
+ 112 18
= 8950 1
+ 5441 5
= 8952 1
+ 417 1
+ 17 112
+ 8955 1
+ 17 113
= 8956 8957
spec 8219 17 8220
spec 8958 1 8959
= 8952 13
spec 7728 5 7729
refl 19
law 8963
subst 8961 18 417 8962 8964
subst 8953 8954 31 8960 8965
= 1 8952
+ 5441 1
+ 112 25
= 8968 8969
= 8352 8260
all 8971
spec 23 17 1529
spec 8972 5 8973
spec 8970 1 8974
subst 8967 19 20 8975 8964
subst 8951 19 31 8966 8976
gen 8977
gen 8978
gen 8979
mp 35 8949 8980
intro 8981
+ 17 13
+ 135 17
= 1 8984
spec 8972 1 8973
spec 8218 5 8986
refl 26
law 8988
subst 8985 26 8983 8987 8989
= 8950 113
refl 20
law 8992
subst 8991 8 13 7637 8993
subst 8951 8983 26 8990 8994
subst 8953 20 26 8995 8975
gen 8996
gen 8997
gen 8998
mp 30 8982 8999
intro 9000
+ 18 176
+ 17 7603
= 9002 9003
imp 21 9004
all 9005
+ 8 0
+ 5 7379
= 9007 9008
ind 21
+ 18 0
= 9011 1
= 1 7381
refl 7379
law 9014
subst 9013 7379 1 7385 9015
refl 8
law 9017
subst 5433 1 7379 9016 9018
add0 8
law 9020
subst 9012 8 9008 9019 9021
mp 9009 9010 9022
+ 5441 6
= 9024 1
s 19
s 8952
= 9027 1
s 20
s 8950
= 9030 1
+ 17 9
+ 112 8626
= 9033 113
= 1 7617
subst 9035 7603 9 8675 7685
refl 9032
law 9037
subst 9034 9 7603 9036 9038
= 1 9033
addS 17 8
law 9041
subst 9040 9032 9029 9042 9038
subst 9031 9032 9003 9039 9043
= 9027 176
refl 9026
law 9046
subst 9045 19 20 1529 9047
subst 9028 9029 9003 9044 9048
addS 18 1
law 9050
subst 9025 9026 9003 9049 9051
intro 9052
gen 9053
mp 9006 9023 9054
gen 9055
gen 9056
mp 24 9001 9057
intro 9058
+ 176 5
= 7603 9060
imp 14 9061
all 9062
= 7379 2
ind 14
+ 0 5
= 1 9066
refl 2
law 9068
subst 9067 2 1 8447 9069
subst 8425 1 2 9070 7385
mp 9064 9065 9071
= 8626 1
s 13
+ 6 17
= 1 9075
spec 11 1 1529
spec 10 5 9077
refl 9060
law 9079
subst 9076 9060 9074 9078 9080
= 8626 176
refl 9
law 9083
subst 9082 8 13 1529 9084
subst 9073 9074 9060 9081 9085
subst 7618 9 9060 9086 8675
intro 9087
gen 9088
mp 9063 9072 9089
gen 9090
mp 16 9059 9091
intro 9092
+ 6 176
s 7603
= 9094 9095
imp 10 9096
all 9097
+ 176 0
= 9099 7380
ind 10
+ 6 0
= 9102 1
subst 7567 1 7379 9016 7592
add0 176
law 9105
subst 9103 176 7380 9104 9106
mp 9100 9101 9107
+ 159 6
= 9109 1
s 7
s 7619
= 9112 1
s 9
s 8626
= 9115 176
refl 9114
law 9117
subst 9116 9 7603 9036 9118
= 9112 176
refl 9111
law 9121
subst 9120 7 9 1529 9122
subst 9113 9114 9095 9119 9123
addS 6 1
law 9125
subst 9110 9111 9095 9124 9126
intro 9127
gen 9128
mp 9098 9108 9129
gen 9130
mp 12 9093 9131
intro 9132
+ 0 176
= 9134 176
imp 3 9135
all 9136
+ 0 0
= 9138 0
ind 3
add0 0
law 9141
mp 9139 9140 9142
+ 0 6
= 9144 1
s 2
s 9066
= 9147 176
refl 9146
law 9149
subst 9148 2 1 1529 9150
addS 0 1
law 9152
subst 9145 9146 176 9151 9153
intro 9154
gen 9155
mp 9137 9143 9156
mp 4 9133 9157"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)) → False)) → False) → False)) → False) → (((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n12) + n13) = n7) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)) → False)) → False) → False)) → False) → (((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n7)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)))) ∧ ((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ (((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n7) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n7) * n11))) + n9)))) ∧ (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n12) + n13) = n7)) → (∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n12) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n12) * n1))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n7) * n1))) + n16)))) ∧ ((((n15 + n14) = n16) → False) → ((n16 + n14) = n15)))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n13 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n14))))))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))))))))))))))) → (n3 = n4)))))))) :=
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
