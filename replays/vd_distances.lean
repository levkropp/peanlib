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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
v n1
s 17
+ 18 2
v n5
* 1 20
s 21
= 19 22
imp 23 6
all 24
imp 25 6
v n6
* 2 22
+ 28 17
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
* 11 20
s 37
= 19 38
imp 39 6
all 40
imp 41 6
* 2 38
+ 43 17
= 27 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 42 49
imp 50 6
= 10 17
imp 51 52
imp 36 53
imp 16 54
imp 9 55
all 56
all 57
all 58
= 12 17
imp 60 6
all 61
imp 62 6
= 19 0
imp 64 6
all 65
imp 66 6
s 4
* 68 27
s 69
= 12 70
imp 71 6
all 72
imp 73 6
v n7
* 2 70
+ 76 10
= 75 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 74 82
imp 83 6
* 1 27
s 85
= 19 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 17
= 75 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
z
+ 17 100
= 101 2
imp 102 6
+ 2 100
= 104 17
imp 103 105
imp 106 6
imp 99 107
imp 108 6
imp 109 6
imp 84 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
imp 67 119
imp 63 120
all 121
all 122
imp 59 123
all 124
all 125
all 126"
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
= 8 6
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
= 7 5
imp 117 89
all 118
imp 119 89
imp 120 89
all 121
s 17
+ 123 1
= 124 5
imp 125 89
all 126
imp 127 89
imp 94 89
imp 128 129
all 130
all 131
+ 5 0
= 133 1
imp 134 89
+ 1 0
= 136 5
imp 135 137
imp 138 94
imp 94 138
imp 140 89
imp 139 141
imp 142 89
all 143
all 144
v n4
s 146
v n6
* 147 148
s 149
= 124 150
imp 151 89
all 152
imp 153 89
v n7
* 1 150
+ 156 17
= 155 157
imp 158 89
all 159
imp 160 89
imp 161 89
imp 154 162
imp 163 89
s 102
* 165 148
s 166
= 7 167
imp 168 89
all 169
imp 170 89
* 1 167
+ 172 5
= 155 173
imp 174 89
all 175
imp 176 89
imp 177 89
imp 171 178
imp 179 89
imp 138 89
imp 180 181
imp 182 89
imp 183 89
imp 164 184
imp 185 89
imp 186 89
all 187
imp 188 89
imp 189 89
all 190
hyp
= 102 17
+ 147 1
= 194 102
imp 195 89
all 196
imp 197 89
v n5
s 199
+ 200 1
= 201 5
imp 202 89
all 203
imp 204 89
= 146 1
imp 206 89
imp 205 207
spec 131 102 192
spec 208 17 209
mp 198 210 192
= 124 167
imp 212 89
all 213
imp 214 89
+ 172 17
= 155 216
imp 217 89
all 218
imp 219 89
imp 220 89
imp 215 221
imp 222 89
+ 165 1
= 224 199
imp 225 89
all 226
imp 227 89
= 194 199
imp 229 89
all 230
imp 231 89
= 201 148
imp 233 89
all 234
imp 235 89
= 194 148
imp 237 89
all 238
imp 239 89
* 200 155
s 241
= 7 242
imp 243 89
all 244
imp 245 89
v n8
* 1 242
+ 248 5
= 247 249
imp 250 89
all 251
imp 252 89
imp 253 89
imp 246 254
imp 255 89
* 147 155
s 257
= 7 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 5
= 247 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
= 146 102
imp 271 272
imp 256 273
imp 240 274
imp 236 275
s 148
+ 277 1
= 278 155
imp 279 89
all 280
imp 281 89
= 124 155
imp 283 89
all 284
imp 285 89
* 277 247
s 287
= 7 288
imp 289 89
all 290
imp 291 89
v n9
* 1 288
+ 294 5
= 293 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 292 300
imp 301 89
* 123 247
s 303
= 7 304
imp 305 89
all 306
imp 307 89
* 1 304
+ 309 5
= 293 310
imp 311 89
all 312
imp 313 89
imp 314 89
imp 308 315
imp 316 89
= 199 5
imp 317 318
imp 302 319
imp 286 320
imp 282 321
all 322
= 224 247
imp 324 89
all 325
imp 326 89
= 124 247
imp 328 89
all 329
imp 330 89
* 165 293
s 332
= 7 333
imp 334 89
all 335
imp 336 89
v n10
* 1 333
+ 339 5
= 338 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 337 345
imp 346 89
* 123 293
s 348
= 7 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 5
= 338 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
imp 362 37
imp 347 363
imp 331 364
imp 327 365
all 366
all 367
spec 368 102 192
spec 323 17 369
spec 276 5 370
= 103 199
imp 372 89
all 373
imp 374 89
= 201 146
imp 376 89
all 377
imp 378 89
+ 146 1
= 380 5
imp 381 89
all 382
imp 383 89
imp 384 205
imp 379 385
= 278 17
imp 387 89
all 388
imp 389 89
= 278 5
imp 391 89
all 392
imp 393 89
imp 98 394
imp 390 395
all 396
spec 115 165 192
spec 397 17 398
spec 386 146 399
mp 198 400 192
= 103 165
imp 402 89
all 403
imp 404 89
= 380 147
imp 406 89
all 407
imp 408 89
= 194 5
imp 410 89
all 411
imp 412 89
imp 413 384
imp 409 414
+ 199 1
= 416 17
imp 417 89
all 418
imp 419 89
= 416 5
imp 421 89
all 422
imp 423 89
imp 98 424
imp 420 425
all 426
spec 115 17 192
spec 427 123 428
spec 415 146 429
spec 92 17 192
mp 405 430 431
mp 228 432 192
mp 375 401 433
mp 232 371 434
mp 228 435 192
mp 164 436 192
= 1 17
+ 17 0
= 439 1
imp 440 89
= 136 17
imp 441 442
= 17 1
imp 443 444
imp 444 443
imp 446 89
imp 445 447
imp 448 89
spec 144 5 192
spec 449 1 450
mp 139 192 192
intro 452
intro 453
mp 142 451 454
intro 455
dne 456
mp 138 457 192
refl 5
law 459
subst 438 5 1 458 460
subst 271 1 5 461 192
mp 223 437 462
mp 193 211 463
intro 464
mp 138 192 192
intro 466
intro 467
mp 182 192 468
intro 469
dne 470
mp 138 465 471
intro 472
mp 180 192 192
intro 474
intro 475
mp 182 192 476
intro 477
dne 478
mp 180 473 479
intro 480
mp 183 192 192
intro 482
intro 483
mp 185 192 484
intro 485
dne 486
mp 183 481 487
intro 488
mp 164 192 192
intro 490
intro 491
mp 185 192 492
intro 493
dne 494
mp 164 489 495
intro 496
mp 186 497 192
mp 89 192 498
intro 499
gen 500
mp 188 192 501
intro 502
dne 503
mp 89 192 504
intro 505
gen 506
mp 191 192 507
intro 508
dne 509
intro 510
intro 511
intro 512
gen 513
gen 514
intro 515
gen 516
gen 517
gen 518
intro 519
add0 1
law 521
= 1 133
mp 135 192 192
refl 136
law 525
subst 523 136 5 524 526
subst 444 136 1 522 527
mp 94 192 528
intro 529
= 1 439
add0 5
law 532
refl 133
law 534
subst 531 133 5 533 535
subst 444 133 1 192 536
mp 94 192 537
intro 538
mp 135 530 539
intro 540
dne 541
intro 542
mp 139 192 543
subst 438 5 1 192 460
subst 134 1 5 545 522
intro 546
intro 547
mp 140 544 548
intro 549
gen 550
gen 551
mp 145 520 552
intro 553
= 124 17
imp 555 89
all 556
imp 557 89
spec 121 5 192
= 8 17
imp 560 89
all 561
imp 562 89
= 224 17
imp 564 89
all 565
imp 566 89
= 224 5
imp 568 89
all 569
imp 570 89
imp 98 571
imp 567 572
= 194 17
imp 574 89
all 575
imp 576 89
imp 98 413
imp 577 578
all 579
spec 115 6 192
spec 580 1 581
spec 573 5 582
mp 128 583 192
= 1 5
spec 100 1 192
spec 99 5 586
mp 585 587 545
mp 563 584 588
mp 558 559 589
intro 590
intro 591
gen 592
gen 593
mp 132 554 594
intro 595
s 1
= 597 0
nz 1
law 599
+ 5 597
= 601 133
+ 1 6
= 603 136
= 6 0
imp 604 605
+ 1 123
= 607 13
= 123 5
imp 608 609
all 610
spec 46 597 192
spec 611 0 612
spec 606 5 613
+ 17 6
= 615 1
+ 123 5
= 617 1
subst 618 5 133 536 192
+ 51 13
= 1 617
+ 51 5
+ 622 1
+ 51 17
+ 624 5
= 625 1
+ 51 8
+ 51 18
+ 51 1
= 628 629
= 25 42
spec 15 5 192
spec 631 1 632
refl 627
law 634
subst 630 8 13 633 635
+ 624 1
+ 51 25
= 637 638
= 623 627
all 640
spec 23 51 192
spec 641 5 642
spec 639 1 643
subst 626 627 620 636 644
= 617 13
= 123 1
+ 5 51
spec 631 51 632
+ 17 51
= 1 650
= 650 1
s 133
s 439
= 654 597
refl 653
law 656
subst 655 133 5 533 657
addS 5 0
law 659
subst 652 653 6 658 660
refl 648
law 662
subst 651 648 6 661 663
subst 647 648 622 649 664
refl 7
law 666
subst 646 6 622 665 667
subst 618 623 620 645 668
subst 621 7 620 669 667
+ 5 629
+ 17 622
= 672 1
+ 17 629
= 674 638
+ 102 8
+ 5 103
= 676 677
all 678
spec 34 5 192
spec 679 51 680
spec 675 1 681
subst 673 627 620 636 682
= 615 25
= 6 1
+ 1 51
spec 15 1 192
spec 14 51 687
= 1 648
= 648 1
s 136
= 653 597
refl 691
law 693
subst 692 136 1 522 694
addS 1 0
law 696
subst 690 691 597 695 697
refl 686
law 699
subst 689 686 597 698 700
subst 685 686 629 688 701
refl 601
law 703
subst 684 597 629 702 704
subst 616 671 620 683 705
subst 616 620 7 670 706
subst 616 7 133 619 707
mp 602 614 708
mp 598 600 709
mp 89 192 710
intro 711
gen 712
mp 119 192 713
intro 714
dne 715
intro 716
gen 717
mp 122 596 718
intro 719
= 380 17
imp 721 89
all 722
imp 723 89
= 416 102
imp 725 89
all 726
imp 727 89
+ 146 8
= 729 17
spec 726 8 192
+ 199 18
= 732 1
= 1 102
+ 146 5
= 1 735
refl 103
law 737
subst 736 103 17 192 738
refl 17
law 740
subst 734 17 103 739 741
= 732 13
= 1 146
+ 199 17
= 1 745
refl 735
law 747
subst 746 735 102 192 748
refl 102
law 750
subst 744 102 735 749 751
+ 5 146
+ 1 753
+ 735 1
+ 745 5
= 1 756
= 756 1
+ 753 1
+ 17 199
+ 760 5
= 761 1
+ 1 146
+ 5 763
spec 679 1 680
spec 32 146 765
+ 5 380
+ 199 5
+ 17 768
= 769 25
+ 1 199
= 416 771
spec 15 146 192
spec 772 1 773
refl 767
law 775
subst 770 380 763 774 776
+ 760 1
+ 17 416
= 778 779
+ 102 5
+ 781 1
= 782 676
all 783
spec 23 5 192
spec 784 146 785
spec 780 1 786
subst 762 767 764 777 787
subst 762 764 754 766 788
= 756 13
spec 772 5 773
refl 755
law 792
subst 790 735 753 791 793
subst 758 759 754 789 794
subst 757 755 754 795 793
+ 146 13
+ 5 17
+ 199 798
= 799 1
+ 1 735
+ 5 745
= 802 8
refl 801
law 804
subst 803 735 753 791 805
+ 199 8
+ 5 416
= 807 808
+ 148 8
+ 148 1
+ 5 811
= 810 812
all 813
spec 34 146 192
spec 814 1 815
spec 809 5 816
subst 800 801 754 806 817
= 732 416
refl 729
law 820
subst 819 8 13 633 821
subst 733 797 754 818 822
subst 733 754 755 796 823
subst 743 735 102 752 824
subst 733 103 17 742 825
mp 730 731 826
intro 827
mp 728 192 828
intro 829
gen 830
mp 106 192 831
intro 832
dne 833
mp 724 192 834
intro 835
gen 836
mp 106 192 837
intro 838
dne 839
intro 840
intro 841
gen 842
gen 843
gen 844
mp 116 720 845
intro 846
spec 96 0 192
subst 440 5 1 192 533
mp 134 848 849
intro 850
intro 851
gen 852
gen 853
mp 101 847 854
intro 855
= 686 597
spec 90 51 192
= 1 6
refl 597
law 860
subst 859 597 629 702 861
subst 690 629 597 862 688
mp 857 858 863
intro 864
gen 865
mp 93 856 866
intro 867
* 69 597
* 5 597
* 17 870
= 869 871
imp 84 872
all 873
* 59 0
* 1 0
* 5 876
= 875 877
ind 84
* 69 0
= 880 1
= 0 1
* 5 0
* 17 0
= 884 70
= 1 883
mul0 1
law 887
refl 876
law 889
subst 886 876 0 888 890
refl 883
law 892
subst 885 0 876 891 893
= 1 884
mul0 5
law 896
subst 895 883 0 897 893
subst 882 883 877 894 898
mul0 59
law 900
subst 881 0 877 899 901
mp 878 879 902
* 102 17
* 904 6
= 905 1
+ 82 69
* 904 5
+ 908 904
= 909 1
+ 83 69
* 102 69
+ 912 904
= 913 1
+ 59 5
* 17 915
+ 69 17
* 102 917
* 102 1
= 918 919
* 17 6
= 1 921
mulS 5 1
law 923
refl 870
law 925
subst 922 870 915 924 926
refl 916
law 928
subst 920 915 870 927 929
= 1 918
+ 69 1
* 102 932
+ 912 919
= 933 934
* 146 8
* 146 5
* 146 1
+ 937 938
= 936 939
all 940
spec 74 17 192
spec 941 59 942
spec 935 5 943
subst 931 916 911 944 929
subst 914 916 871 930 945
+ 1 904
= 909 947
refl 907
law 949
subst 948 82 83 192 950
subst 910 911 871 946 951
mulS 69 1
law 953
subst 906 907 871 952 954
intro 955
gen 956
mp 874 903 957
gen 958
gen 959
mp 87 868 960
intro 961
+ 102 17
* 963 5
= 964 1
* 1 18
* 5 963
= 967 1
* 1 17
+ 969 64
* 5 102
* 5 17
+ 971 972
= 973 1
+ 70 64
* 102 5
+ 976 972
+ 976 1
= 977 978
spec 66 1 192
spec 65 5 980
refl 975
law 982
subst 979 64 59 981 983
+ 1 972
= 973 985
spec 65 17 980
refl 970
law 988
subst 986 969 70 987 989
subst 974 975 77 984 990
* 5 103
+ 971 59
= 992 993
spec 74 1 192
spec 73 17 995
spec 994 5 996
subst 968 970 77 991 997
* 963 1
* 1 963
= 999 1000
spec 66 18 192
spec 1001 1 1002
subst 965 966 77 998 1003
gen 1004
gen 1005
gen 1006
mp 81 962 1007
intro 1008
* 17 601
* 17 597
+ 69 1011
= 1010 1012
imp 72 1013
all 1014
* 5 136
+ 59 883
= 1016 1017
ind 72
* 17 133
= 1020 1
= 69 1
+ 59 0
+ 69 0
= 1024 932
refl 1023
law 1026
subst 1025 0 883 898 1027
= 1 1024
add0 59
law 1030
subst 1029 1023 59 1031 1027
subst 1022 1023 1017 1028 1032
= 1020 70
refl 1016
law 1035
subst 1034 136 1 522 1036
subst 1021 59 1017 1033 1037
mp 1018 1019 1038
* 102 615
= 1040 1
* 17 9
s 18
* 102 1043
= 1044 1
+ 68 17
* 102 18
+ 1047 102
= 1048 1
+ 71 17
+ 904 976
+ 1051 102
= 1052 1
+ 70 17
+ 69 1054
+ 976 102
+ 904 1056
+ 904 1
= 1057 1058
* 102 6
= 1 1060
mulS 17 1
law 1062
refl 1011
law 1064
subst 1061 1011 1054 1063 1065
refl 1055
law 1067
subst 1059 1054 1011 1066 1068
+ 1051 1
+ 904 978
= 1070 1071
* 146 102
+ 1073 5
+ 1074 1
+ 1073 8
= 1075 1076
all 1077
spec 23 69 192
spec 1078 70 1079
spec 1072 17 1080
subst 1053 1055 1012 1069 1081
+ 1 102
= 1048 1083
refl 1046
law 1085
subst 1084 68 71 192 1086
subst 1049 1050 1012 1082 1087
mulS 17 8
law 1089
subst 1045 1046 1012 1088 1090
= 1040 919
addS 5 1
law 1093
refl 1010
law 1095
subst 1092 601 9 1094 1096
subst 1041 1042 1012 1091 1097
intro 1098
gen 1099
mp 1015 1039 1100
gen 1101
gen 1102
mp 75 1009 1103
intro 1104
* 597 5
= 870 1106
imp 65 1107
all 1108
= 876 48
ind 65
= 883 1
* 0 5
= 1 1113
spec 49 1 192
refl 48
law 1116
subst 1114 48 0 1115 1117
subst 1112 0 48 1118 888
mp 1110 1111 1119
= 921 1
= 917 1
+ 64 5
* 6 17
= 1 1124
spec 62 1 192
spec 61 5 1126
refl 1106
law 1128
subst 1125 1106 1123 1127 1129
= 917 42
refl 915
law 1132
subst 1131 59 64 192 1133
subst 1122 1123 1106 1130 1134
subst 1121 915 1106 1135 924
intro 1136
gen 1137
mp 1109 1120 1138
gen 1139
mp 67 1105 1140
intro 1141
* 6 597
+ 870 597
= 1143 1144
imp 61 1145
all 1146
* 597 0
+ 876 0
= 1148 1149
ind 61
* 6 0
= 1152 1
+ 883 0
= 1 1154
add0 876
law 1156
refl 1149
law 1158
subst 1155 1149 876 1157 1159
subst 882 876 1149 1160 891
mul0 597
law 1162
subst 1153 0 1149 1161 1163
mp 1150 1151 1164
* 123 6
= 1166 1
+ 58 6
* 123 5
+ 1169 123
= 1170 1
+ 60 6
+ 69 5
+ 1173 123
= 1174 1
+ 60 5
s 1176
+ 1173 17
s 1178
= 1179 1
+ 915 1
s 1181
+ 917 5
s 1183
= 1184 1
+ 915 597
+ 917 6
= 1187 603
refl 1186
law 1189
subst 1188 915 870 927 1190
= 1 1187
addS 915 1
law 1193
subst 1192 1186 1182 1194 1190
subst 1185 1186 1144 1191 1195
= 1179 597
+ 1173 1
+ 932 5
= 1198 1199
+ 904 5
+ 1201 1
+ 1058 5
= 1202 1203
all 1204
spec 29 59 192
spec 1205 1 1206
spec 1200 5 1207
refl 1177
law 1209
subst 1197 1176 1181 1208 1210
subst 1180 1182 1144 1196 1211
addS 60 5
law 1213
subst 1175 1177 1144 1212 1214
= 1170 607
refl 1168
law 1217
subst 1216 58 60 192 1218
subst 1171 1172 1144 1215 1219
mulS 6 1
law 1221
subst 1167 1168 1144 1220 1222
intro 1223
gen 1224
mp 1147 1165 1225
gen 1226
mp 63 1142 1227
intro 1228
* 51 597
= 1230 597
imp 56 1231
all 1232
* 51 0
= 1234 0
ind 56
mul0 51
law 1237
mp 1235 1236 1238
* 51 6
= 1240 1
+ 55 51
* 51 5
+ 1243 51
= 1244 1
+ 55 0
s 1246
+ 1243 0
s 1248
= 1249 1
s 55
s 1243
= 1252 597
refl 1251
law 1254
subst 1253 55 1 192 1255
= 1249 597
add0 55
law 1258
refl 1247
law 1260
subst 1257 1246 55 1259 1261
subst 1250 1251 597 1256 1262
addS 55 0
law 1264
subst 1245 1247 597 1263 1265
mulS 51 1
law 1267
subst 1241 1242 597 1266 1268
intro 1269
gen 1270
mp 1233 1239 1271
mp 57 1229 1272
intro 1273
* 5 51
= 1275 1
+ 876 1
+ 883 5
= 1278 1
spec 3 1 192
= 1278 13
refl 1277
law 1282
subst 1281 876 0 888 1283
subst 1279 2 1 1280 1284
mulS 1 0
law 1286
subst 1276 1277 1 1285 1287
gen 1288
mp 54 1274 1289
intro 1290
* 0 597
= 1292 0
imp 49 1293
all 1294
* 0 0
= 1296 0
ind 49
mul0 0
law 1299
mp 1297 1298 1300
* 0 6
= 1302 1
+ 48 0
+ 1113 0
= 1305 1
add0 48
law 1307
subst 1306 48 0 192 1308
mulS 0 1
law 1310
subst 1303 1304 0 1309 1311
intro 1312
gen 1313
mp 1295 1301 1314
mp 50 1291 1315
intro 1316
= 103 25
imp 1318 193
= 380 8
= 146 5
imp 1320 1321
all 1322
spec 40 17 192
spec 1323 5 1324
spec 1319 1 1325
= 781 1
+ 5 102
= 1328 1
spec 14 5 687
subst 1329 13 8 1330 192
= 103 1083
spec 15 17 192
spec 1332 1 1333
subst 1327 42 8 1331 1334
mp 36 1326 1335
intro 1336
gen 1337
gen 1338
gen 1339
mp 47 1317 1340
intro 1341
+ 17 597
= 1343 601
imp 1344 37
imp 38 1345
all 1346
= 133 136
imp 1348 94
ind 38
subst 440 136 1 522 192
subst 444 133 1 1351 536
intro 1352
mp 1349 1350 1353
s 25
= 1355 9
inj 25 8
law 1357
s 781
= 1359 1
+ 102 6
= 1361 1
subst 1362 601 9 1094 192
= 1 1361
addS 17 1
law 1365
refl 1343
law 1367
subst 1364 1343 1355 1366 1368
subst 1360 1343 9 1363 1369
mp 1356 1358 1370
mp 36 192 1371
intro 1372
intro 1373
gen 1374
mp 1347 1354 1375
gen 1376
gen 1377
mp 41 1342 1378
intro 1379
+ 102 18
= 1381 1
+ 963 5
= 1383 1
+ 798 1
+ 17 102
+ 1386 1
+ 17 103
= 1387 1388
spec 784 17 785
spec 1389 1 1390
= 1383 13
spec 1332 5 1333
refl 19
law 1394
subst 1392 18 798 1393 1395
subst 1384 1385 31 1391 1396
= 1 1383
+ 963 1
+ 102 25
= 1399 1400
= 755 729
all 1402
spec 23 17 192
spec 1403 5 1404
spec 1401 1 1405
subst 1398 19 20 1406 1395
subst 1382 19 31 1397 1407
gen 1408
gen 1409
gen 1410
mp 35 1380 1411
intro 1412
+ 17 13
+ 781 17
= 1 1415
spec 1403 1 1404
spec 783 5 1417
refl 26
law 1419
subst 1416 26 1414 1418 1420
= 1381 103
refl 20
law 1423
subst 1422 8 13 633 1424
subst 1382 1414 26 1421 1425
subst 1384 20 26 1426 1406
gen 1427
gen 1428
gen 1429
mp 30 1413 1430
intro 1431
+ 18 597
+ 17 601
= 1433 1434
imp 21 1435
all 1436
+ 8 0
+ 5 136
= 1438 1439
ind 21
+ 18 0
= 1442 1
= 18 25
subst 523 136 1 522 526
refl 8
law 1446
subst 1444 1 136 1445 1447
add0 8
law 1449
subst 1443 8 1439 1448 1450
mp 1440 1441 1451
+ 963 6
= 1453 1
s 19
s 1383
= 1456 1
s 20
s 1381
= 1459 1
+ 17 9
+ 102 1043
= 1462 103
= 1 615
subst 1464 601 9 1094 704
refl 1461
law 1466
subst 1463 9 601 1465 1467
= 1 1462
addS 17 8
law 1470
subst 1469 1461 1458 1471 1467
subst 1460 1461 1434 1468 1472
= 1456 597
refl 1455
law 1475
subst 1474 19 20 192 1476
subst 1457 1458 1434 1473 1477
addS 18 1
law 1479
subst 1454 1455 1434 1478 1480
intro 1481
gen 1482
mp 1437 1452 1483
gen 1484
gen 1485
mp 24 1432 1486
intro 1487
+ 597 5
= 601 1489
imp 14 1490
all 1491
= 136 2
ind 14
+ 0 5
= 1 1495
refl 2
law 1497
subst 1496 2 1 1280 1498
subst 134 1 2 1499 522
mp 1493 1494 1500
= 1043 1
s 13
+ 6 17
= 1 1504
spec 11 1 192
spec 10 5 1506
refl 1489
law 1508
subst 1505 1489 1503 1507 1509
= 1043 597
refl 9
law 1512
subst 1511 8 13 192 1513
subst 1502 1503 1489 1510 1514
subst 616 9 1489 1515 1094
intro 1516
gen 1517
mp 1492 1501 1518
gen 1519
mp 16 1488 1520
intro 1521
+ 6 597
s 601
= 1523 1524
imp 10 1525
all 1526
+ 597 0
= 1528 691
ind 10
+ 6 0
= 1531 1
= 6 597
subst 1533 1 136 1445 861
add0 597
law 1535
subst 1532 597 691 1534 1536
mp 1529 1530 1537
+ 123 6
= 1539 1
s 7
s 617
= 1542 1
s 9
s 1043
= 1545 597
refl 1544
law 1547
subst 1546 9 601 1465 1548
= 1542 597
refl 1541
law 1551
subst 1550 7 9 192 1552
subst 1543 1544 1524 1549 1553
addS 6 1
law 1555
subst 1540 1541 1524 1554 1556
intro 1557
gen 1558
mp 1527 1538 1559
gen 1560
mp 12 1522 1561
intro 1562
+ 0 597
= 1564 597
imp 3 1565
all 1566
+ 0 0
= 1568 0
ind 3
add0 0
law 1571
mp 1569 1570 1572
+ 0 6
= 1574 1
s 2
s 1495
= 1577 597
refl 1576
law 1579
subst 1578 2 1 192 1580
addS 0 1
law 1582
subst 1575 1576 597 1581 1583
intro 1584
gen 1585
mp 1567 1573 1586
mp 4 1563 1587"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)) → False)) → False) → False)) → False) → (n3 = n4)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((n5 + 0) = n6) → False) → ((n6 + 0) = n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n3) + n6) = n2)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ n4) * n1))) + n5)))) → (n3 = n4)))))))) → (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) ∧ (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ ((((n5 + 0) = n6) → False) → ((n6 + 0) = n5)))))) → False))))))))) :=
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
