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
s 40
v n9
* 50 51
s 52
= 30 53
imp 54 9
all 55
imp 56 9
v n10
* 3 53
+ 59 13
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
v n8
s 68
* 69 51
s 70
= 24 71
imp 72 9
all 73
imp 74 9
* 3 71
+ 76 5
= 58 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 75 82
imp 83 9
+ 5 13
= 85 3
imp 86 9
+ 3 13
= 88 5
imp 87 89
imp 90 9
imp 84 91
imp 92 9
imp 93 9
imp 67 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
* 13 5
s 103
+ 104 3
s 32
* 106 33
s 107
= 105 108
imp 109 9
all 110
imp 111 9
* 3 108
+ 113 103
= 40 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 112 119
imp 120 9
imp 121 9
imp 102 122
imp 123 9
imp 124 9
imp 49 125
imp 126 9
imp 127 9
all 128
imp 129 9
imp 130 9
all 131
imp 132 9
imp 28 133
all 134
imp 135 9
imp 22 136
imp 137 9
imp 138 9
imp 22 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 144 9
all 145
imp 146 9
all 147
all 148
all 149"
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
v n5
s 125
v n8
* 126 127
s 128
= 107 129
imp 130 51
all 131
imp 132 51
v n9
* 1 129
+ 135 17
= 134 136
imp 137 51
all 138
imp 139 51
imp 140 51
imp 133 141
imp 142 51
v n7
s 144
* 145 127
s 146
= 7 147
imp 148 51
all 149
imp 150 51
* 1 147
+ 152 5
= 134 153
imp 154 51
all 155
imp 156 51
imp 157 51
imp 151 158
imp 159 51
+ 5 17
= 161 1
imp 162 51
= 37 5
imp 163 164
imp 165 51
imp 160 166
imp 167 51
imp 168 51
imp 143 169
imp 170 51
imp 171 51
all 172
imp 173 51
imp 174 51
all 175
imp 176 51
* 17 5
s 178
+ 179 1
s 108
* 181 109
s 182
= 180 183
imp 184 51
all 185
imp 186 51
* 1 183
+ 188 178
= 46 189
imp 190 51
all 191
imp 192 51
imp 193 51
imp 187 194
imp 195 51
imp 196 51
imp 177 197
imp 198 51
imp 199 51
imp 124 200
imp 201 51
imp 202 51
all 203
imp 204 51
imp 205 51
all 206
imp 207 51
imp 105 208
all 209
imp 210 51
imp 101 211
imp 212 51
imp 213 51
imp 101 214
imp 215 51
imp 216 51
all 217
imp 218 51
= 17 94
imp 220 51
all 221
imp 222 51
imp 223 51
imp 92 224
imp 225 51
= 125 117
imp 227 51
all 228
imp 229 51
imp 230 51
imp 115 231
imp 232 51
* 126 134
s 234
= 107 235
imp 236 51
all 237
imp 238 51
v n10
* 1 235
+ 241 17
= 240 242
imp 243 51
all 244
imp 245 51
imp 246 51
imp 239 247
imp 248 51
s 127
* 250 134
s 251
= 7 252
imp 253 51
all 254
imp 255 51
* 1 252
+ 257 5
= 240 258
imp 259 51
all 260
imp 261 51
imp 262 51
imp 256 263
imp 264 51
imp 265 166
imp 266 51
imp 267 51
imp 249 268
imp 269 51
imp 270 51
all 271
imp 272 51
imp 273 51
all 274
imp 275 51
= 125 189
imp 277 51
all 278
imp 279 51
imp 280 51
imp 187 281
imp 282 51
imp 283 51
imp 276 284
imp 285 51
imp 286 51
imp 233 287
imp 288 51
imp 289 51
all 290
imp 291 51
imp 292 51
all 293
imp 294 51
imp 105 295
all 296
imp 297 51
imp 226 298
imp 299 51
imp 300 51
imp 226 301
imp 302 51
imp 303 51
all 304
imp 305 51
imp 306 51
hyp
spec 307 46 308
* 46 46
s 310
= 86 311
imp 312 51
all 313
imp 314 51
* 1 311
+ 316 46
= 46 317
imp 318 51
all 319
imp 320 51
imp 321 51
imp 315 322
imp 323 51
* 108 46
s 325
= 107 326
imp 327 51
all 328
imp 329 51
* 1 326
+ 331 17
= 46 332
imp 333 51
all 334
imp 335 51
imp 336 51
imp 330 337
imp 338 51
* 126 144
s 340
= 107 341
imp 342 51
all 343
imp 344 51
* 1 341
+ 346 17
= 127 347
imp 348 51
all 349
imp 350 51
imp 351 51
imp 345 352
imp 353 51
v n6
s 355
* 356 144
s 357
= 7 358
imp 359 51
all 360
imp 361 51
* 1 358
+ 363 5
= 127 364
imp 365 51
all 366
imp 367 51
imp 368 51
imp 362 369
imp 370 51
imp 371 166
imp 372 51
imp 373 51
imp 354 374
imp 375 51
imp 376 51
all 377
imp 378 51
imp 379 51
all 380
imp 381 51
* 181 46
s 383
= 180 384
imp 385 51
all 386
imp 387 51
* 1 384
+ 389 178
= 46 390
imp 391 51
all 392
imp 393 51
imp 394 51
imp 388 395
imp 396 51
imp 397 51
imp 382 398
imp 399 51
imp 400 51
imp 339 401
imp 402 51
imp 403 51
all 404
imp 405 51
imp 406 51
all 407
imp 408 51
imp 105 409
all 410
imp 411 51
imp 324 412
imp 413 51
imp 414 51
imp 324 415
imp 416 51
spec 217 46 308
= 85 311
= 85 1
= 86 5
imp 421 51
all 422
imp 423 51
imp 420 424
spec 62 85 308
spec 425 311 426
+ 46 46
= 1 311
= 311 1
= 1 428
= 428 1
+ 46 0
s 433
s 1
= 434 435
add0 46
law 437
refl 434
law 439
subst 436 433 46 438 440
addS 46 0
law 442
subst 432 434 85 441 443
refl 428
law 445
subst 431 428 85 444 446
= 311 435
spec 48 46 308
refl 311
law 450
subst 448 310 46 449 451
subst 430 85 428 447 452
subst 429 311 428 453 451
subst 420 428 311 454 447
mp 419 427 455
mp 315 308 456
* 0 311
+ 458 46
= 46 459
spec 319 0 308
= 1 459
= 459 1
+ 0 46
spec 3 46 308
+ 1 46
= 459 466
= 458 1
* 0 428
spec 44 428 308
= 458 43
refl 458
law 472
subst 471 311 428 453 473
subst 468 469 0 470 474
refl 459
law 476
subst 467 458 0 475 477
subst 463 464 46 465 478
subst 462 459 46 479 477
mp 460 461 480
intro 481
mp 321 457 482
intro 483
mp 324 308 484
spec 83 1 308
= 107 0
imp 487 51
all 488
imp 489 51
= 107 5
imp 491 51
all 492
imp 493 51
imp 54 494
imp 490 495
+ 108 1
= 497 17
imp 498 51
all 499
imp 500 51
= 497 5
imp 502 51
all 503
imp 504 51
imp 60 505
imp 501 506
all 507
spec 77 435 308
spec 508 0 509
spec 496 1 510
mp 105 511 308
spec 54 1 308
mp 54 512 513
mp 82 486 514
intro 515
dne 516
intro 517
gen 518
mp 411 485 519
intro 520
mp 414 485 521
intro 522
mp 417 418 523
intro 524
mp 219 309 525
intro 526
gen 527
gen 528
gen 529
intro 530
= 435 0
nz 1
law 533
+ 5 435
+ 5 0
= 535 536
+ 1 6
+ 1 0
= 538 539
= 6 0
imp 540 541
+ 1 106
= 543 13
= 106 5
imp 544 545
all 546
spec 41 435 308
spec 547 0 548
spec 542 5 549
+ 17 6
= 551 1
+ 106 5
= 553 1
+ 17 0
= 1 555
add0 5
law 557
refl 536
law 559
subst 556 536 5 558 560
subst 554 5 536 561 308
+ 46 13
= 1 553
+ 46 5
+ 565 1
+ 46 17
+ 567 5
= 568 1
+ 46 8
+ 46 18
+ 46 1
= 571 572
= 25 37
spec 15 5 308
spec 574 1 575
refl 570
law 577
subst 573 8 13 576 578
+ 567 1
+ 46 25
= 580 581
= 566 570
all 583
spec 23 46 308
spec 584 5 585
spec 582 1 586
subst 569 570 563 579 587
= 553 13
= 106 1
+ 5 46
spec 574 46 575
+ 17 46
= 1 593
= 593 1
s 536
s 555
= 597 435
refl 596
law 599
subst 598 536 5 558 600
addS 5 0
law 602
subst 595 596 6 601 603
refl 591
law 605
subst 594 591 6 604 606
subst 590 591 565 592 607
refl 7
law 609
subst 589 6 565 608 610
subst 554 566 563 588 611
subst 564 7 563 612 610
+ 5 572
+ 17 565
= 615 1
+ 17 572
= 617 581
+ 64 8
+ 5 65
= 619 620
all 621
spec 29 5 308
spec 622 46 623
spec 618 1 624
subst 616 570 563 579 625
= 551 25
= 6 1
spec 15 1 308
spec 14 46 629
= 1 591
= 591 1
s 539
= 596 435
add0 1
law 635
refl 633
law 637
subst 634 539 1 636 638
addS 1 0
law 640
subst 632 633 435 639 641
refl 466
law 643
subst 631 466 435 642 644
subst 628 466 572 630 645
refl 535
law 647
subst 627 435 572 646 648
subst 552 614 563 626 649
subst 552 563 7 613 650
subst 552 7 536 562 651
mp 537 550 652
mp 532 534 653
mp 51 308 654
intro 655
gen 656
mp 81 308 657
intro 658
dne 659
intro 660
gen 661
mp 84 531 662
intro 663
+ 109 1
= 665 17
imp 666 51
all 667
imp 668 51
+ 125 1
= 670 64
imp 671 51
all 672
imp 673 51
+ 109 8
= 675 17
spec 672 8 308
+ 125 18
= 678 1
= 1 64
+ 109 5
= 1 681
refl 65
law 683
subst 682 65 17 308 684
refl 17
law 686
subst 680 17 65 685 687
= 678 13
= 1 109
+ 125 17
= 1 691
refl 681
law 693
subst 692 681 64 308 694
refl 64
law 696
subst 690 64 681 695 697
+ 5 109
+ 1 699
+ 681 1
+ 691 5
= 1 702
= 702 1
+ 699 1
+ 17 125
+ 706 5
= 707 1
+ 1 109
+ 5 709
spec 622 1 623
spec 27 109 711
+ 5 665
+ 125 5
+ 17 714
= 715 25
+ 1 125
= 670 717
spec 15 109 308
spec 718 1 719
refl 713
law 721
subst 716 665 709 720 722
+ 706 1
+ 17 670
= 724 725
+ 64 5
+ 727 1
= 728 619
all 729
spec 23 5 308
spec 730 109 731
spec 726 1 732
subst 708 713 710 723 733
subst 708 710 700 712 734
= 702 13
spec 718 5 719
refl 701
law 738
subst 736 681 699 737 739
subst 704 705 700 735 740
subst 703 701 700 741 739
+ 109 13
+ 125 161
= 744 1
+ 1 681
+ 5 691
= 747 8
refl 746
law 749
subst 748 681 699 737 750
+ 125 8
+ 5 670
= 752 753
+ 355 8
+ 355 1
+ 5 756
= 755 757
all 758
spec 29 109 308
spec 759 1 760
spec 754 5 761
subst 745 746 700 751 762
= 678 670
refl 675
law 765
subst 764 8 13 576 766
subst 679 743 700 763 767
subst 679 700 701 742 768
subst 689 681 64 698 769
subst 679 65 17 688 770
mp 676 677 771
intro 772
mp 674 308 773
intro 774
gen 775
mp 68 308 776
intro 777
dne 778
mp 669 308 779
intro 780
gen 781
mp 68 308 782
intro 783
dne 784
intro 785
intro 786
gen 787
gen 788
gen 789
mp 78 664 790
intro 791
= 536 1
spec 58 0 308
= 555 1
subst 795 5 1 308 558
mp 793 794 796
intro 797
intro 798
gen 799
gen 800
mp 63 792 801
intro 802
spec 52 1 308
spec 3 1 308
mp 3 804 805
intro 806
gen 807
mp 55 803 808
intro 809
* 46 435
= 811 435
imp 48 812
all 813
* 46 0
= 815 0
ind 48
mul0 46
law 818
mp 816 817 819
* 46 6
= 821 1
+ 47 46
+ 87 46
= 824 1
+ 47 0
s 826
+ 87 0
s 828
= 829 1
s 47
= 88 435
refl 831
law 833
subst 832 47 1 308 834
= 829 435
add0 47
law 837
refl 827
law 839
subst 836 826 47 838 840
subst 830 831 435 835 841
addS 47 0
law 843
subst 825 827 435 842 844
mulS 46 1
law 846
subst 822 823 435 845 847
intro 848
gen 849
mp 814 820 850
mp 49 810 851
intro 852
* 0 435
= 854 0
imp 44 855
all 856
* 0 0
= 858 0
ind 44
mul0 0
law 861
mp 859 860 862
* 0 6
= 864 1
+ 43 0
* 0 5
+ 867 0
= 868 1
add0 43
law 870
subst 869 43 0 308 871
mulS 0 1
law 873
subst 865 866 0 872 874
intro 875
gen 876
mp 857 863 877
mp 45 853 878
intro 879
= 65 25
= 64 17
imp 881 882
= 665 8
= 109 5
imp 884 885
all 886
spec 35 17 308
spec 887 5 888
spec 883 1 889
= 727 1
+ 5 64
= 892 1
spec 14 5 629
subst 893 13 8 894 308
+ 1 64
= 65 896
spec 15 17 308
spec 897 1 898
subst 891 37 8 895 899
mp 31 890 900
intro 901
gen 902
gen 903
gen 904
mp 42 880 905
intro 906
+ 17 435
= 908 535
imp 909 32
imp 33 910
all 911
= 536 539
imp 913 56
ind 33
= 17 1
subst 795 539 1 636 308
subst 916 536 1 917 561
intro 918
mp 914 915 919
s 25
= 921 9
inj 25 8
law 923
s 727
= 925 1
+ 64 6
= 927 1
addS 5 1
law 929
subst 928 535 9 930 308
= 1 927
addS 17 1
law 933
refl 908
law 935
subst 932 908 921 934 936
subst 926 908 9 931 937
mp 922 924 938
mp 31 308 939
intro 940
intro 941
gen 942
mp 912 920 943
gen 944
gen 945
mp 36 907 946
intro 947
+ 64 18
= 949 1
+ 64 17
+ 951 5
= 952 1
+ 161 1
+ 17 64
+ 955 1
+ 17 65
= 956 957
spec 730 17 731
spec 958 1 959
= 952 13
spec 897 5 898
refl 19
law 963
subst 961 18 161 962 964
subst 953 954 26 960 965
= 1 952
+ 951 1
+ 64 25
= 968 969
= 701 675
all 971
spec 23 17 308
spec 972 5 973
spec 970 1 974
subst 967 19 20 975 964
subst 950 19 26 966 976
gen 977
gen 978
gen 979
mp 30 948 980
intro 981
+ 18 435
+ 17 535
= 983 984
imp 21 985
all 986
+ 8 0
+ 5 539
= 988 989
ind 21
+ 18 0
= 992 1
= 18 25
= 1 536
refl 539
law 996
subst 995 539 1 636 997
refl 8
law 999
subst 994 1 539 998 1000
add0 8
law 1002
subst 993 8 989 1001 1003
mp 990 991 1004
+ 951 6
= 1006 1
s 19
s 952
= 1009 1
s 20
s 949
= 1012 1
+ 17 9
s 18
+ 64 1015
= 1016 65
= 1 551
subst 1018 535 9 930 648
refl 1014
law 1020
subst 1017 9 535 1019 1021
= 1 1016
addS 17 8
law 1024
subst 1023 1014 1011 1025 1021
subst 1013 1014 984 1022 1026
= 1009 435
refl 1008
law 1029
subst 1028 19 20 308 1030
subst 1010 1011 984 1027 1031
addS 18 1
law 1033
subst 1007 1008 984 1032 1034
intro 1035
gen 1036
mp 987 1005 1037
gen 1038
gen 1039
mp 24 982 1040
intro 1041
+ 435 5
= 535 1043
imp 14 1044
all 1045
= 539 2
ind 14
+ 0 5
= 1 1049
refl 2
law 1051
subst 1050 2 1 805 1052
subst 793 1 2 1053 636
mp 1047 1048 1054
= 1015 1
s 13
+ 6 17
= 1 1058
spec 11 1 308
spec 10 5 1060
refl 1043
law 1062
subst 1059 1043 1057 1061 1063
= 1015 435
refl 9
law 1066
subst 1065 8 13 308 1067
subst 1056 1057 1043 1064 1068
subst 552 9 1043 1069 930
intro 1070
gen 1071
mp 1046 1055 1072
gen 1073
mp 16 1042 1074
intro 1075
+ 6 435
s 535
= 1077 1078
imp 10 1079
all 1080
+ 435 0
= 1082 633
ind 10
+ 6 0
= 1085 1
= 6 435
refl 435
law 1088
subst 1087 1 539 998 1089
add0 435
law 1091
subst 1086 435 633 1090 1092
mp 1083 1084 1093
+ 106 6
= 1095 1
s 7
s 553
= 1098 1
s 9
s 1015
= 1101 435
refl 1100
law 1103
subst 1102 9 535 1019 1104
= 1098 435
refl 1097
law 1107
subst 1106 7 9 308 1108
subst 1099 1100 1078 1105 1109
addS 6 1
law 1111
subst 1096 1097 1078 1110 1112
intro 1113
gen 1114
mp 1081 1094 1115
gen 1116
mp 12 1076 1117
intro 1118
+ 0 435
= 1120 435
imp 3 1121
all 1122
+ 0 0
= 1124 0
ind 3
add0 0
law 1127
mp 1125 1126 1128
+ 0 6
= 1130 1
s 2
s 1049
= 1133 435
refl 1132
law 1135
subst 1134 2 1 308 1136
addS 0 1
law 1138
subst 1131 1132 435 1137 1139
intro 1140
gen 1141
mp 1123 1129 1142
mp 4 1119 1143"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = 0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n8)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n2) * n1))) + n9)) → False)) → False) → False)) → False) → (((((n8 + n7) = n9) → False) → ((n9 + n7) = n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = 0)) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n5) * n1))) + n8)))) ∧ (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n2) * n1))) + n9)))) ∧ ((((n8 + n7) = n9) → False) → ((n9 + n7) = n8)))))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 * n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n7)))))))))))))))))) :=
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
