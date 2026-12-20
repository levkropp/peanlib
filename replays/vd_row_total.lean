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
v n5
= 44 45
imp 46 9
all 47
imp 48 9
s 13
+ 50 3
* 24 26
s 52
= 51 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 13
= 45 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
s 45
v n11
* 67 68
s 69
= 51 70
imp 71 9
all 72
imp 73 9
v n12
* 3 70
+ 76 13
= 75 77
imp 78 9
all 79
imp 80 9
imp 81 9
imp 74 82
imp 83 9
v n10
s 85
* 86 68
s 87
= 44 88
imp 89 9
all 90
imp 91 9
* 3 88
+ 93 5
= 75 94
imp 95 9
all 96
imp 97 9
imp 98 9
imp 92 99
imp 100 9
+ 5 13
= 102 3
imp 103 9
+ 3 13
= 105 5
imp 104 106
imp 107 9
imp 101 108
imp 109 9
imp 110 9
imp 84 111
imp 112 9
imp 113 9
all 114
imp 115 9
imp 116 9
all 117
imp 118 9
* 13 5
s 120
+ 121 3
s 24
* 123 26
s 124
= 122 125
imp 126 9
all 127
imp 128 9
* 3 125
+ 130 120
= 45 131
imp 132 9
all 133
imp 134 9
imp 135 9
imp 129 136
imp 137 9
imp 138 9
imp 119 139
imp 140 9
imp 141 9
imp 66 142
imp 143 9
imp 144 9
all 145
imp 146 9
imp 147 9
all 148
imp 149 9
imp 49 150
all 151
imp 152 9
imp 42 153
imp 154 9
imp 155 9
imp 22 156
imp 157 9
imp 158 9
all 159
imp 160 9
imp 161 9
all 162
imp 163 9
imp 164 9
all 165
imp 166 9
all 167
all 168
all 169
all 170"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 7 0
imp 233 89
all 234
imp 235 89
s 112
* 237 127
s 238
= 169 239
imp 240 89
all 241
imp 242 89
v n5
* 1 239
+ 245 17
= 244 246
imp 247 89
all 248
imp 249 89
imp 250 89
imp 243 251
imp 252 89
s 244
v n9
* 254 255
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n10
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
v n8
s 272
* 273 255
s 274
= 7 275
imp 276 89
all 277
imp 278 89
* 1 275
+ 280 5
= 262 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 279 286
imp 287 89
+ 5 17
= 289 1
imp 290 89
= 42 5
imp 291 292
imp 293 89
imp 288 294
imp 295 89
imp 296 89
imp 271 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
s 69
+ 306 1
s 237
* 308 127
s 309
= 307 310
imp 311 89
all 312
imp 313 89
* 1 310
+ 315 69
= 244 316
imp 317 89
all 318
imp 319 89
imp 320 89
imp 314 321
imp 322 89
imp 323 89
imp 305 324
imp 325 89
imp 326 89
imp 253 327
imp 328 89
imp 329 89
all 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 236 335
all 336
imp 337 89
imp 232 338
imp 339 89
imp 340 89
imp 232 341
imp 342 89
imp 343 89
all 344
imp 345 89
imp 346 89
all 347
imp 348 89
all 349
all 350
all 351
+ 51 1
= 353 6
imp 354 89
all 355
imp 356 89
all 357
= 7 237
imp 359 89
all 360
imp 361 89
* 237 1
+ 363 5
= 364 17
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
imp 371 89
all 372
imp 373 89
all 374
all 375
* 168 112
s 377
= 7 378
imp 379 89
all 380
imp 381 89
* 378 1
+ 383 5
= 384 127
imp 385 89
all 386
imp 387 89
imp 388 89
imp 382 389
imp 390 89
* 1 378
+ 392 5
= 127 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 382 398
imp 399 89
imp 391 400
all 401
all 402
all 403
all 404
imp 400 89
all 406
imp 407 89
all 408
all 409
all 410
imp 106 201
imp 412 89
all 413
imp 414 89
all 415
all 416
s 127
v n6
* 418 419
s 420
= 169 421
imp 422 89
all 423
imp 424 89
v n7
* 1 421
+ 427 17
= 426 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 425 433
imp 434 89
* 254 419
s 436
= 7 437
imp 438 89
all 439
imp 440 89
* 1 437
+ 442 5
= 426 443
imp 444 89
all 445
imp 446 89
imp 447 89
imp 441 448
imp 449 89
imp 450 294
imp 451 89
imp 452 89
imp 435 453
imp 454 89
imp 455 89
all 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
all 464
all 465
all 466
all 467
= 353 17
imp 469 89
all 470
imp 471 89
= 353 5
imp 473 89
all 474
imp 475 89
= 353 69
imp 477 89
all 478
imp 479 89
imp 476 480
imp 472 481
all 482
all 483
* 112 1
= 485 17
imp 486 89
all 487
imp 488 89
= 485 69
imp 490 89
all 491
imp 492 89
imp 489 493
all 494
all 495
all 496
imp 173 108
all 498
all 499
= 25 69
imp 501 89
all 502
imp 503 89
imp 476 504
all 505
all 506
= 8 112
imp 508 89
all 509
imp 510 89
= 59 17
imp 512 89
all 513
imp 514 89
imp 511 515
imp 476 516
all 517
imp 121 89
imp 518 519
imp 520 89
imp 521 89
imp 476 522
imp 523 89
imp 524 89
all 525
imp 526 89
all 527
all 528
imp 476 197
all 530
* 5 5
* 5 532
s 533
= 58 534
imp 535 89
all 536
imp 537 89
imp 476 538
all 539
* 112 17
* 541 59
* 148 70
= 542 543
all 544
all 545
all 546
all 547
= 353 127
imp 549 89
all 550
imp 551 89
= 8 127
imp 553 89
all 554
imp 555 89
= 59 244
imp 557 89
all 558
imp 559 89
imp 556 560
imp 476 561
all 562
= 25 112
imp 564 89
all 565
imp 566 89
= 7 17
imp 568 89
all 569
imp 570 89
* 168 244
s 572
* 573 5
* 237 244
s 575
* 576 1
s 577
= 574 578
imp 579 89
all 580
imp 581 89
imp 582 89
all 583
imp 584 89
imp 571 585
imp 567 586
imp 563 587
imp 552 588
all 589
all 590
all 591
all 592
s 70
* 5 594
+ 595 1
* 17 596
s 597
* 306 594
= 598 599
all 600
all 601
all 602
= 59 112
imp 604 89
all 605
imp 606 89
imp 204 607
imp 476 608
all 609
= 7 112
imp 611 89
all 612
imp 613 89
* 6 127
s 615
* 616 1
* 239 17
s 618
= 617 619
imp 620 89
all 621
imp 622 89
imp 614 623
all 624
imp 625 89
all 626
imp 627 89
imp 610 628
imp 472 629
all 630
all 631
s 363
+ 541 5
* 633 634
+ 17 635
* 1 634
+ 637 17
* 638 237
+ 639 5
= 636 640
all 641
all 642
all 643
all 644
* 239 1
= 646 5
imp 647 89
all 648
imp 649 89
+ 244 5
= 651 246
imp 652 89
all 653
imp 654 89
imp 655 89
imp 243 656
imp 657 89
imp 650 658
imp 253 659
all 660
all 661
all 662
all 663
all 664
= 353 112
imp 666 89
all 667
imp 668 89
= 59 127
imp 670 89
all 671
imp 672 89
imp 511 673
imp 476 674
all 675
= 5 246
imp 677 89
all 678
imp 679 89
imp 680 89
imp 243 681
imp 682 89
= 169 244
imp 684 89
all 685
imp 686 89
* 168 419
s 688
= 7 689
imp 690 89
all 691
imp 692 89
* 1 689
+ 694 5
= 426 695
imp 696 89
all 697
imp 698 89
imp 699 89
imp 693 700
imp 701 89
= 112 695
imp 703 89
all 704
imp 705 89
imp 706 89
imp 693 707
imp 708 89
imp 702 709
imp 687 710
all 711
all 712
imp 713 89
imp 683 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 511 719
imp 676 720
imp 669 721
all 722
all 723
all 724
all 725
imp 400 556
all 727
all 728
all 729
all 730
imp 200 571
all 732
all 733
+ 418 1
= 735 254
imp 736 89
all 737
imp 738 89
* 418 5
+ 740 112
= 741 244
* 418 1
+ 743 17
= 744 244
imp 745 204
imp 742 746
imp 739 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 237
imp 755 89
all 756
imp 757 89
+ 363 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 364 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 362 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 400 391
all 780
all 781
all 782
all 783
= 7 239
imp 785 89
all 786
imp 787 89
+ 245 5
= 244 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 253 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 702 822
imp 687 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 518 830
imp 476 831
all 832
all 833
all 834
all 835
+ 237 1
s 740
= 837 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 112
= 17 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
= 169 419
imp 852 89
all 853
imp 854 89
* 168 426
s 856
= 7 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 5
= 272 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 400
imp 855 871
all 872
all 873
imp 874 89
imp 851 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 880 89
all 881
imp 882 89
all 883
all 884
all 885
all 886
* 254 5
s 888
= 735 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 127
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
= 7 419
imp 903 89
all 904
imp 905 89
v n12
* 254 907
s 908
= 169 909
imp 910 89
all 911
imp 912 89
v n13
* 1 909
+ 915 17
= 914 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 913 921
imp 922 89
v n11
s 924
* 925 907
s 926
= 7 927
imp 928 89
all 929
imp 930 89
* 1 927
+ 932 5
= 914 933
imp 934 89
all 935
imp 936 89
imp 937 89
imp 931 938
imp 939 89
imp 940 294
imp 941 89
imp 942 89
imp 923 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 951 324
imp 952 89
imp 953 89
imp 253 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 906 962
all 963
imp 964 89
imp 902 965
imp 966 89
imp 967 89
imp 232 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
* 254 426
s 977
= 169 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 17
= 272 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
s 419
* 992 426
s 993
= 7 994
imp 995 89
all 996
imp 997 89
* 1 994
+ 999 5
= 272 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 998 1005
imp 1006 89
imp 1007 294
imp 1008 89
imp 1009 89
imp 991 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
* 127 112
s 1019
+ 1020 1
s 254
* 1022 5
s 1023
= 1021 1024
imp 1025 89
all 1026
imp 1027 89
* 1 1024
+ 1029 1019
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1028 1035
imp 1036 89
= 7 992
imp 1038 89
all 1039
imp 1040 89
imp 1041 962
all 1042
imp 1043 89
imp 1037 1044
imp 1045 89
imp 1046 89
imp 232 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1018 1055
imp 976 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
= 7 244
imp 1064 89
all 1065
imp 1066 89
* 254 924
s 1068
= 169 1069
imp 1070 89
all 1071
imp 1072 89
* 1 1069
+ 1074 17
= 907 1075
imp 1076 89
all 1077
imp 1078 89
imp 1079 89
imp 1073 1080
imp 1081 89
s 262
* 1083 924
s 1084
= 7 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 5
= 907 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
imp 1098 294
imp 1099 89
imp 1100 89
imp 1082 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 324
imp 1110 89
imp 1111 89
imp 253 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1067 1120
all 1121
imp 1122 89
imp 851 1123
imp 1124 89
imp 1125 89
imp 232 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
s 418
* 1138 5
s 1139
= 837 1140
imp 1141 89
all 1142
imp 1143 89
* 1 1140
+ 1145 112
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1144 1151
imp 1152 89
= 7 254
imp 1154 89
all 1155
imp 1156 89
imp 1157 1120
all 1158
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 232 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1137 1174
all 1175
= 837 219
imp 1177 89
all 1178
imp 1179 89
+ 224 112
= 17 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1180 1186
imp 1187 89
* 254 262
s 1189
= 169 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 17
= 924 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
s 255
* 1204 262
s 1205
= 7 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 5
= 924 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 294
imp 1220 89
imp 1221 89
imp 1203 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 324
imp 1231 89
imp 1232 89
imp 253 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 236 1241
all 1242
imp 1243 89
imp 1188 1244
imp 1245 89
imp 1246 89
imp 232 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
all 1256
imp 1257 89
ind 1137
hyp
spec 1256 51 1260
* 273 262
s 1262
= 7 1263
imp 1264 89
all 1265
imp 1266 89
* 1 1263
+ 1268 5
= 924 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1267 1274
imp 1275 89
imp 1276 294
imp 1277 89
imp 1278 89
imp 1203 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 324
imp 1288 89
imp 1289 89
imp 253 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 236 1298
all 1299
imp 1300 89
imp 232 1301
imp 1302 89
imp 1303 89
imp 232 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
= 907 264
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 261 1317
imp 1318 89
= 907 281
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 279 1324
imp 1325 89
imp 1326 294
imp 1327 89
imp 1328 89
imp 1319 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
imp 1337 324
imp 1338 89
imp 1339 89
imp 253 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 236 1348
all 1349
imp 1350 89
imp 232 1351
imp 1352 89
imp 1353 89
imp 232 1354
imp 1355 89
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
all 1362
spec 351 17 1260
spec 1363 5 1364
spec 1312 1 1365
mp 349 1261 1366
intro 1367
mp 1258 1259 1368
= 837 1024
imp 1370 89
all 1371
imp 1372 89
+ 1029 112
= 17 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1373 1379
imp 1380 89
imp 1381 1044
imp 1382 89
imp 1383 89
imp 232 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1018 89
all 1396
* 418 272
s 1398
= 169 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 17
= 255 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
s 426
* 1413 272
s 1414
= 7 1415
imp 1416 89
all 1417
imp 1418 89
* 1 1415
+ 1420 5
= 255 1421
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
imp 1419 1426
imp 1427 89
imp 1428 294
imp 1429 89
imp 1430 89
imp 1412 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
* 418 255
s 1443
= 169 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 17
= 262 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
= 7 257
imp 1458 89
all 1459
imp 1460 89
+ 263 5
= 262 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 294
imp 1470 89
imp 1471 89
imp 1457 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
all 1483
= 924 428
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 425 1489
imp 1490 89
= 924 443
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 441 1496
imp 1497 89
imp 1498 294
imp 1499 89
imp 1500 89
imp 1491 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
all 1512
all 1513
spec 467 127 1260
spec 1514 112 1515
spec 1484 17 1516
spec 1442 5 1517
s 992
* 1519 5
s 1520
= 837 1521
imp 1522 89
all 1523
imp 1524 89
* 1 1521
+ 1526 112
= 17 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
= 7 1413
imp 1535 89
all 1536
imp 1537 89
* 254 914
s 1539
= 169 1540
imp 1541 89
all 1542
imp 1543 89
v n14
* 1 1540
+ 1546 17
= 1545 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 89
imp 1544 1552
imp 1553 89
s 907
* 1555 914
s 1556
= 7 1557
imp 1558 89
all 1559
imp 1560 89
* 1 1557
+ 1562 5
= 1545 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1561 1568
imp 1569 89
imp 1570 294
imp 1571 89
imp 1572 89
imp 1554 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 324
imp 1582 89
imp 1583 89
imp 253 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1538 1592
all 1593
imp 1594 89
imp 1534 1595
imp 1596 89
imp 1597 89
imp 232 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
spec 1607 59 1260
+ 254 1
* 992 5
s 1612
= 1611 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 244
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
= 7 426
imp 1627 89
all 1628
imp 1629 89
imp 1630 1592
all 1631
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
imp 232 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
* 992 272
s 1645
= 169 1646
imp 1647 89
all 1648
imp 1649 89
* 1 1646
+ 1651 17
= 255 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1650 1657
imp 1658 89
imp 1659 1431
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
* 244 112
s 1668
+ 1669 1
= 1670 1521
imp 1671 89
all 1672
imp 1673 89
+ 1526 1668
= 17 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1674 1680
imp 1681 89
imp 1682 1595
imp 1683 89
imp 1684 89
imp 232 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1667 1693
imp 1644 1694
* 1413 5
s 1696
= 735 1697
imp 1698 89
all 1699
imp 1700 89
* 1 1697
+ 1702 127
= 17 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
imp 1701 1708
imp 1709 89
= 7 272
imp 1711 89
all 1712
imp 1713 89
* 254 1545
s 1715
= 169 1716
imp 1717 89
all 1718
imp 1719 89
v n15
* 1 1716
+ 1722 17
= 1721 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1720 1728
imp 1729 89
s 914
* 1731 1545
s 1732
= 7 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 5
= 1721 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 294
imp 1747 89
imp 1748 89
imp 1730 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 324
imp 1758 89
imp 1759 89
imp 253 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1714 1768
all 1769
imp 1770 89
imp 1710 1771
imp 1772 89
imp 1773 89
imp 232 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
* 1413 255
s 1783
= 169 1784
imp 1785 89
all 1786
imp 1787 89
* 1 1784
+ 1789 17
= 262 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1788 1795
imp 1796 89
imp 1797 297
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
s 1413
* 1806 5
s 1807
= 1021 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 1019
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
= 7 273
imp 1822 89
all 1823
imp 1824 89
imp 1825 1768
all 1826
imp 1827 89
imp 1821 1828
imp 1829 89
imp 1830 89
imp 232 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1805 1839
imp 1782 1840
all 1841
* 254 1721
s 1843
= 169 1844
imp 1845 89
all 1846
imp 1847 89
v n16
* 1 1844
+ 1850 17
= 1849 1851
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
imp 1848 1856
imp 1857 89
s 1545
* 1859 1721
s 1860
= 7 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 5
= 1849 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
imp 1874 294
imp 1875 89
imp 1876 89
imp 1858 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 324
imp 1886 89
imp 1887 89
imp 253 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 906 1896
all 1897
imp 1898 89
imp 902 1899
imp 1900 89
imp 1901 89
imp 232 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1041 1896
all 1911
imp 1912 89
imp 1037 1913
imp 1914 89
imp 1915 89
imp 232 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1230 1924
imp 1910 1925
all 1926
all 1927
* 254 1849
s 1929
= 169 1930
imp 1931 89
all 1932
imp 1933 89
v n17
* 1 1930
+ 1936 17
= 1935 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1934 1942
imp 1943 89
* 925 1849
s 1945
= 7 1946
imp 1947 89
all 1948
imp 1949 89
* 1 1946
+ 1951 5
= 1935 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1950 1957
imp 1958 89
imp 1959 294
imp 1960 89
imp 1961 89
imp 1944 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 324
imp 1971 89
imp 1972 89
imp 253 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
imp 906 1981
all 1982
imp 1983 89
imp 902 1984
imp 1985 89
imp 1986 89
imp 232 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
* 992 924
s 1996
= 7 1997
imp 1998 89
all 1999
imp 2000 89
* 1 1997
+ 2002 5
= 907 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2001 2008
imp 2009 89
imp 2010 294
imp 2011 89
imp 2012 89
imp 1082 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 1041 1981
all 2022
imp 2023 89
imp 1037 2024
imp 2025 89
imp 2026 89
imp 232 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2021 2035
imp 1995 2036
all 2037
all 2038
all 2039
v n18
= 2041 916
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 913 2046
imp 2047 89
= 2041 933
imp 2049 89
all 2050
imp 2051 89
imp 2052 89
imp 931 2053
imp 2054 89
imp 2055 294
imp 2056 89
imp 2057 89
imp 2048 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 324
imp 2067 89
imp 2068 89
imp 253 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 906 2077
all 2078
imp 2079 89
imp 902 2080
imp 2081 89
imp 2082 89
imp 232 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
= 914 984
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 982 2096
imp 2097 89
= 914 1000
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 998 2103
imp 2104 89
imp 2105 294
imp 2106 89
imp 2107 89
imp 2098 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 1041 2077
all 2117
imp 2118 89
imp 1037 2119
imp 2120 89
imp 2121 89
imp 232 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2116 2130
imp 2091 2131
all 2132
all 2133
all 2134
all 2135
spec 1062 244 1260
spec 2136 127 2137
spec 2040 112 2138
spec 1928 17 2139
spec 1842 5 2140
spec 1695 1 2141
mp 976 2142 1260
mp 1018 2143 1260
mp 1055 1610 2144
intro 2145
mp 1609 1260 2146
intro 2147
gen 2148
mp 1397 1518 2149
intro 2150
dne 2151
mp 1395 1260 2152
intro 2153
gen 2154
mp 1136 1260 2155
intro 2156
dne 2157
intro 2158
gen 2159
mp 1176 1369 2160
gen 2161
gen 2162
gen 2163
intro 2164
* 244 127
s 2166
+ 2167 1
= 2168 1521
imp 2169 89
all 2170
imp 2171 89
+ 1526 2166
= 17 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 2172 2178
imp 2179 89
imp 2180 1595
imp 2181 89
imp 2182 89
imp 232 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
* 419 244
s 2192
+ 2193 1
= 2194 1808
imp 2195 89
all 2196
imp 2197 89
+ 1813 2192
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 1828
imp 2207 89
imp 2208 89
imp 232 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 169 1204
imp 2218 89
all 2219
imp 2220 89
= 7 573
imp 2222 89
all 2223
imp 2224 89
* 1 573
+ 2226 5
= 419 2227
imp 2228 89
all 2229
imp 2230 89
imp 2231 89
imp 2225 2232
imp 2233 89
imp 2234 400
imp 2221 2235
all 2236
all 2237
imp 2238 89
imp 2206 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
s 273
* 2247 5
s 2248
= 837 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 112
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
= 169 1083
imp 2263 89
all 2264
imp 2265 89
imp 702 400
imp 2266 2267
all 2268
all 2269
imp 2270 89
imp 2262 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
= 255 863
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 861 2284
imp 2285 89
imp 2286 400
imp 855 2287
all 2288
all 2289
imp 2290 89
imp 851 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
all 2299
all 2300
spec 886 5 1260
spec 2301 1 2302
spec 884 418 2303
spec 2279 541 2304
* 426 419
s 2306
+ 2307 1
= 2308 2249
imp 2309 89
all 2310
imp 2311 89
+ 2254 2306
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
= 7 1204
imp 2321 89
all 2322
imp 2323 89
imp 2324 1896
all 2325
imp 2326 89
imp 2320 2327
imp 2328 89
imp 2329 89
imp 232 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
* 272 426
s 2339
+ 2340 1
s 1204
* 2342 5
s 2343
= 2341 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 2339
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
= 7 1083
imp 2358 89
all 2359
imp 2360 89
s 1721
* 2362 1849
s 2363
= 7 2364
imp 2365 89
all 2366
imp 2367 89
* 1 2364
+ 2369 5
= 1935 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2368 2375
imp 2376 89
imp 2377 294
imp 2378 89
imp 2379 89
imp 1944 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 324
imp 2389 89
imp 2390 89
imp 253 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2361 2399
all 2400
imp 2401 89
imp 2357 2402
imp 2403 89
imp 2404 89
imp 232 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
= 112 225
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 223 2418
imp 2419 89
= 112 2313
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2312 2425
imp 2426 89
= 419 246
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 243 2432
imp 2433 89
= 419 316
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 314 2439
imp 2440 89
imp 2441 89
imp 1885 2442
imp 2443 89
imp 2444 89
imp 2434 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2324 2453
all 2454
imp 2455 89
imp 2427 2456
imp 2457 89
imp 2458 89
imp 2420 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
spec 2411 5 1260
spec 2462 1 1260
* 51 112
s 2467
= 217 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 51
= 127 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
= 353 1413
imp 2482 89
all 2483
imp 2484 89
= 353 273
imp 2486 89
all 2487
imp 2488 89
* 51 127
s 2490
= 7 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 5
= 244 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
* 51 17
s 2505
= 7 2506
imp 2507 89
all 2508
imp 2509 89
* 1 2506
+ 2511 5
= 112 2512
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
imp 2510 2517
imp 2518 89
imp 2504 2519
imp 2489 2520
spec 2237 0 1260
spec 2521 51 2522
spec 357 419 1260
mp 2485 2523 2524
mp 2481 2525 1260
mp 232 1260 2526
mp 2206 1260 1260
= 1 426
imp 2529 89
* 237 419
s 2531
= 169 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 17
= 426 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
* 308 419
s 2546
= 307 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 69
= 426 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 89
imp 1757 2561
imp 2562 89
imp 2563 89
imp 2545 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
= 7 255
imp 2572 89
all 2573
imp 2574 89
* 237 426
s 2576
= 169 2577
imp 2578 89
all 2579
imp 2580 89
* 1 2577
+ 2582 17
= 272 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2581 2588
imp 2589 89
* 308 426
s 2591
= 307 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 69
= 272 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 1885 2606
imp 2607 89
imp 2608 89
imp 2590 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2575 2617
spec 2618 1 1260
mp 1714 2619 1260
* 418 244
s 2621
= 169 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 17
= 419 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
* 992 1721
s 2636
= 169 2637
imp 2638 89
all 2639
imp 2640 89
* 1 2637
+ 2642 17
= 1849 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2641 2648
imp 2649 89
imp 2650 1877
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
* 1138 244
s 2659
= 307 2660
imp 2661 89
all 2662
imp 2663 89
* 1 2660
+ 2665 69
= 419 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 2664 2671
imp 2672 89
imp 2673 89
imp 2658 2674
imp 2675 89
imp 2676 89
imp 2635 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
= 169 437
imp 2686 89
all 2687
imp 2688 89
+ 442 17
= 426 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2689 2695
imp 2696 89
* 1413 1849
s 2698
= 169 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 17
= 1935 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
imp 2712 2380
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
* 1022 419
s 2721
= 307 2722
imp 2723 89
all 2724
imp 2725 89
* 1 2722
+ 2727 69
= 426 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2726 2733
imp 2734 89
imp 2735 89
imp 2720 2736
imp 2737 89
imp 2738 89
imp 2697 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
= 837 2622
imp 2748 89
all 2749
imp 2750 89
+ 2627 112
= 419 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2751 2757
imp 2758 89
s 148
+ 2760 1
= 2761 2660
imp 2762 89
all 2763
imp 2764 89
+ 2665 148
= 419 2766
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
imp 2658 2774
imp 2775 89
imp 2776 89
imp 2759 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
spec 2745 5 1260
spec 2780 1 1260
= 837 1083
imp 2785 89
all 2786
imp 2787 89
= 735 925
imp 2789 89
all 2790
imp 2791 89
* 418 426
s 2793
= 7 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 5
= 272 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
= 7 2622
imp 2808 89
all 2809
imp 2810 89
+ 2627 5
= 419 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2807 2819
imp 2792 2820
= 169 1555
imp 2822 89
all 2823
imp 2824 89
* 168 272
s 2826
= 7 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 5
= 255 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 702
imp 2825 2841
all 2842
spec 2843 17 1260
spec 2821 5 2844
mp 2788 2845 1260
mp 2545 2846 1260
mp 253 1260 2847
mp 1757 1260 1260
+ 308 1
= 2850 1083
imp 2851 89
all 2852
imp 2853 89
+ 1138 1
= 2855 925
imp 2856 89
all 2857
imp 2858 89
* 1138 426
s 2860
= 7 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 5
= 272 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
= 7 2660
imp 2875 89
all 2876
imp 2877 89
+ 2665 5
= 419 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
imp 2874 2886
imp 2859 2887
spec 2843 168 1260
spec 2888 59 2889
= 837 262
imp 2891 89
all 2892
imp 2893 89
= 735 5
imp 2895 89
all 2896
imp 2897 89
= 2855 6
imp 2899 89
all 2900
imp 2901 89
imp 2898 2902
spec 175 168 1260
spec 2903 255 2904
mp 2894 2905 1260
mp 2854 2890 2906
mp 2560 2907 1260
mp 323 2849 2908
intro 2909
mp 1759 2848 2910
intro 2911
mp 1762 2784 2912
intro 2913
mp 2782 2783 2914
intro 2915
intro 2916
mp 2560 1260 1260
intro 2918
intro 2919
mp 2562 1260 2920
intro 2921
dne 2922
mp 2560 2917 2923
intro 2924
intro 2849
intro 2926
mp 2562 1260 2927
intro 2928
dne 2929
mp 1757 2925 2930
intro 2931
mp 2563 1260 1260
intro 2933
intro 2934
mp 2565 1260 2935
intro 2936
dne 2937
mp 2563 2932 2938
intro 2939
mp 2545 1260 1260
intro 2941
intro 2942
mp 2565 1260 2943
intro 2944
dne 2945
mp 2545 2940 2946
intro 2947
mp 2566 2948 1260
mp 2747 1260 2949
intro 2950
gen 2951
mp 2568 1260 2952
intro 2953
dne 2954
mp 2685 1260 2955
intro 2956
gen 2957
mp 2571 2620 2958
intro 2959
dne 2960
intro 2961
= 8 272
imp 2963 89
all 2964
imp 2965 89
spec 210 1 1260
spec 209 426 2967
spec 499 1 1260
spec 498 426 2969
mp 1825 2970 1260
mp 2966 2968 2971
mp 2530 2972 1260
mp 1714 2962 2973
mp 1768 1260 2974
intro 2975
= 169 576
imp 2977 89
all 2978
imp 2979 89
* 1 576
+ 2981 17
= 419 2982
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2980 2987
imp 2988 89
* 308 244
s 2990
= 307 2991
imp 2992 89
all 2993
imp 2994 89
* 1 2991
+ 2996 69
= 419 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
imp 2995 3002
imp 3003 89
imp 3004 89
imp 1885 3005
imp 3006 89
imp 3007 89
imp 2989 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 1 5
refl 1
law 3018
subst 3017 1 426 1260 3019
+ 273 1
* 1204 112
s 3022
= 3021 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 272
= 127 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
* 925 914
s 3037
= 169 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 17
= 1545 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 1573
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
* 272 5
s 3060
+ 3061 1
* 2342 112
s 3063
= 3062 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 3060
= 127 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 89
imp 3059 3078
imp 3079 89
imp 3080 89
imp 3036 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
* 1083 127
s 3087
= 169 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 17
= 244 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
* 1555 1545
s 3102
= 169 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 17
= 1721 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
imp 3116 1749
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
s 1083
* 3125 127
s 3126
= 307 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 69
= 244 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 89
imp 3124 3141
imp 3142 89
imp 3143 89
imp 3101 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
spec 3150 419 1260
+ 1413 1
* 273 17
s 3153
= 3152 3154
imp 3155 89
all 3156
imp 3157 89
* 1 3154
+ 3159 426
= 112 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 3158 3165
imp 3166 89
* 1083 907
s 3168
= 169 3169
imp 3170 89
all 3171
imp 3172 89
* 1 3169
+ 3174 17
= 914 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3173 3180
imp 3181 89
+ 5 426
= 3183 1
imp 3184 89
+ 1 426
= 3186 5
imp 3185 3187
imp 3188 89
imp 940 3189
imp 3190 89
imp 3191 89
imp 3182 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
* 2247 17
s 3201
= 2308 3202
imp 3203 89
all 3204
imp 3205 89
* 1 3202
+ 3207 2306
= 112 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3206 3213
imp 3214 89
imp 3215 89
imp 3200 3216
imp 3217 89
imp 3218 89
imp 3167 3219
imp 3220 89
spec 3084 244 1260
* 273 127
s 3223
= 3152 3224
imp 3225 89
all 3226
imp 3227 89
* 1 3224
+ 3229 426
= 244 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
imp 3228 3235
imp 3236 89
= 3021 273
imp 3238 89
all 3239
imp 3240 89
+ 1204 1
= 3242 1204
imp 3243 89
all 3244
imp 3245 89
* 1204 244
s 3247
= 7 3248
imp 3249 89
all 3250
imp 3251 89
* 1 3248
+ 3253 5
= 419 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
imp 3252 3259
imp 3260 89
= 7 3023
imp 3262 89
all 3263
imp 3264 89
+ 3028 5
= 127 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 3261 3273
imp 3246 3274
= 244 815
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 813 3280
imp 3281 89
imp 702 3282
imp 2266 3283
all 3284
spec 3285 426 1260
spec 3275 419 3286
spec 92 1413 1260
mp 3241 3287 3288
mp 3237 3289 1260
mp 3167 1260 3290
mp 3200 1260 1260
mp 3215 3292 1260
intro 3293
mp 3218 3291 3294
intro 3295
mp 3221 3222 3296
intro 3297
mp 3086 3151 3298
intro 3299
subst 3016 426 1 3020 3300
mp 1768 1260 3301
intro 3302
mp 2530 2976 3303
intro 3304
dne 3305
intro 3306
gen 3307
mp 1827 2528 3308
intro 3309
mp 2208 2527 3310
intro 3311
mp 2211 2466 3312
intro 3313
mp 2464 2465 3314
intro 3315
intro 3316
mp 2238 1260 1260
intro 3318
intro 3319
mp 2240 1260 3320
intro 3321
dne 3322
mp 2238 3317 3323
intro 3324
intro 2528
intro 3326
mp 2240 1260 3327
intro 3328
dne 3329
mp 2206 3325 3330
intro 3331
mp 2241 3332 1260
mp 2413 1260 3333
intro 3334
gen 3335
mp 2243 1260 3336
intro 3337
dne 3338
mp 2338 1260 3339
intro 3340
gen 3341
mp 2246 2305 3342
intro 3343
dne 3344
intro 3345
mp 964 1260 1260
intro 3347
intro 3348
mp 966 1260 3349
intro 3350
dne 3351
mp 964 3346 3352
intro 3353
mp 902 1260 1260
intro 3355
intro 3356
mp 966 1260 3357
intro 3358
dne 3359
mp 902 3354 3360
intro 3361
mp 967 1260 1260
intro 3363
intro 3364
mp 969 1260 3365
intro 3366
dne 3367
mp 967 3362 3368
intro 3369
mp 232 1260 1260
intro 3371
intro 3372
mp 969 1260 3373
intro 3374
dne 3375
mp 232 3370 3376
intro 3377
mp 970 3378 1260
mp 2217 1260 3379
intro 3380
gen 3381
mp 972 1260 3382
intro 3383
dne 3384
mp 2191 1260 3385
intro 3386
gen 3387
mp 975 1260 3388
intro 3389
dne 3390
intro 3391
intro 3392
gen 3393
gen 3394
gen 3395
gen 3396
gen 3397
gen 3398
mp 1063 2165 3399
intro 3400
imp 556 515
imp 476 3402
all 3403
+ 244 17
+ 3405 1
= 3406 5
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
imp 3413 89
imp 476 3414
imp 3415 89
imp 3416 89
all 3417
+ 419 112
+ 3419 1
= 3420 5
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 518 3425
imp 3426 89
imp 3427 89
imp 476 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
spec 528 113 1260
spec 3433 5 3434
= 169 426
imp 3436 89
all 3437
imp 3438 89
imp 2840 400
imp 3439 3440
all 3441
all 3442
imp 3443 89
imp 902 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 870 822
imp 855 3453
all 3454
all 3455
imp 3456 89
all 3457
+ 244 1
= 3459 5
imp 3460 89
all 3461
imp 3462 89
= 8 244
imp 3464 89
all 3465
imp 3466 89
imp 3467 515
imp 476 3468
all 3469
+ 419 1
= 3471 5
imp 3472 89
all 3473
imp 3474 89
imp 2840 822
imp 3439 3476
all 3477
all 3478
imp 3479 89
all 3480
imp 3481 89
imp 3475 3482
imp 3470 3483
imp 476 3484
+ 426 1
= 3486 5
imp 3487 89
all 3488
imp 3489 89
* 168 255
s 3491
= 7 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 5
= 262 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3505 822
imp 687 3506
all 3507
all 3508
imp 3509 89
all 3510
imp 3511 89
imp 3490 3512
imp 518 3513
imp 476 3514
all 3515
+ 272 1
= 3517 5
imp 3518 89
all 3519
imp 3520 89
= 924 695
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 693 3526
imp 3527 89
imp 3528 822
imp 687 3529
all 3530
all 3531
imp 3532 89
all 3533
imp 3534 89
imp 3521 3535
imp 518 3536
imp 476 3537
all 3538
all 3539
spec 835 127 1260
spec 3540 112 3541
spec 3516 17 3542
spec 3485 1 3543
mp 476 3544 1260
mp 3404 3545 1260
= 3459 3405
imp 3547 89
all 3548
imp 3549 89
= 3471 3419
imp 3551 89
all 3552
imp 3553 89
imp 3424 3475
imp 3554 3555
= 3486 17
imp 3557 89
all 3558
imp 3559 89
imp 108 3490
imp 3560 3561
all 3562
+ 127 5
spec 125 127 1260
spec 3563 3564 3565
spec 3556 1 3566
= 3564 3564
spec 3548 5 1260
refl 3564
law 3570
mp 3568 3569 3571
intro 3572
mp 3550 3567 3573
mp 3410 3574 1260
mp 3463 3546 3575
= 169 272
imp 3577 89
all 3578
imp 3579 89
imp 3505 400
imp 3580 3581
all 3582
all 3583
imp 3584 89
imp 1626 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
* 254 112
s 3594
= 735 3595
imp 3596 89
all 3597
imp 3598 89
* 1 3595
+ 3600 127
= 5 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
imp 3599 3606
imp 3607 89
= 127 2227
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 2225 3613
imp 3614 89
= 112 2227
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 2225 3620
imp 3621 89
imp 3615 3622
imp 3439 3623
all 3624
all 3625
imp 3626 89
imp 3608 3627
imp 3628 89
imp 3629 89
all 3630
imp 3467 607
imp 476 3632
all 3633
= 8 419
imp 3635 89
all 3636
imp 3637 89
imp 3638 673
imp 476 3639
all 3640
* 992 127
s 3642
= 169 3643
imp 3644 89
all 3645
imp 3646 89
* 1 3643
+ 3648 17
= 5 3649
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
imp 3647 3654
imp 3655 89
= 244 695
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 693 3661
imp 3662 89
imp 3663 709
imp 3580 3664
all 3665
all 3666
imp 3667 89
imp 3656 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 511 3673
imp 3641 3674
imp 669 3675
imp 511 560
imp 476 3677
all 3678
= 5 2982
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 2980 3684
imp 3685 89
= 419 863
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 861 3691
imp 3692 89
= 112 863
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 861 3698
imp 3699 89
imp 3693 3700
imp 687 3701
all 3702
all 3703
imp 3704 89
imp 3686 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 556 3710
imp 3679 3711
imp 552 3712
all 3713
spec 725 1 1260
spec 724 5 3715
spec 3714 112 3716
spec 3676 17 3717
mp 472 3718 1260
mp 3634 3719 1260
= 3420 17
imp 3721 89
all 3722
imp 3723 89
= 113 3419
imp 3725 89
all 3726
imp 3727 89
+ 426 127
= 128 3729
imp 3730 89
all 3731
imp 3732 89
+ 3729 1
= 3734 5
imp 3735 89
all 3736
imp 3737 89
imp 3738 807
imp 3733 3739
= 3459 17
imp 3741 89
all 3742
imp 3743 89
imp 108 3463
imp 3744 3745
all 3746
spec 125 17 1260
spec 3747 3405 3748
spec 3740 5 3749
+ 17 244
= 3751 3405
spec 3726 244 1260
+ 1 112
= 113 3754
spec 15 17 1260
spec 3755 244 3756
mp 3752 3753 3757
intro 3758
mp 3728 3750 3759
mp 3724 3760 1260
mp 117 3720 3761
+ 992 1
= 3763 1697
imp 3764 89
all 3765
imp 3766 89
+ 1702 419
= 17 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
= 169 255
imp 3776 89
all 3777
imp 3778 89
* 168 262
s 3780
= 7 3781
imp 3782 89
all 3783
imp 3784 89
* 1 3781
+ 3786 5
= 924 3787
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
imp 3785 3792
imp 3793 89
imp 3794 400
imp 3779 3795
all 3796
all 3797
imp 3798 89
imp 3775 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
spec 3805 1 1260
imp 2840 3622
imp 3439 3809
all 3810
all 3811
imp 3812 89
imp 3608 3813
imp 3814 89
spec 3588 17 1260
mp 3608 1260 1260
= 837 272
imp 3818 89
all 3819
imp 3820 89
= 7 2532
imp 3822 89
all 3823
imp 3824 89
+ 2537 5
= 244 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 3825 3831
imp 3832 89
= 127 3826
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3825 3838
imp 3839 89
imp 3833 3840
imp 3821 3841
= 244 863
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 861 3847
imp 3848 89
imp 3693 3849
imp 3779 3850
all 3851
spec 3852 5 1260
spec 3842 1 3853
mp 3439 3854 1260
* 237 255
s 3856
= 7 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 5
= 262 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
imp 3870 3833
imp 3821 3871
imp 3794 3693
imp 3779 3873
all 3874
spec 3875 5 1260
spec 3872 1 3876
mp 3439 3877 1260
mp 2840 3878 1260
mp 3615 3855 3879
intro 3880
intro 3881
gen 3882
gen 3883
mp 3812 3817 3884
intro 3885
mp 3815 3816 3886
intro 3887
mp 3590 3808 3888
intro 3889
intro 3890
mp 3626 1260 1260
intro 3892
intro 3893
mp 3628 1260 3894
intro 3895
dne 3896
mp 3626 3891 3897
intro 3898
intro 3817
intro 3900
mp 3628 1260 3901
intro 3902
dne 3903
mp 3608 3899 3904
intro 3905
mp 3629 3906 1260
mp 3807 1260 3907
intro 3908
gen 3909
mp 3631 3762 3910
intro 3911
dne 3912
mp 3593 1260 3913
intro 3914
gen 3915
mp 3458 3576 3916
intro 3917
dne 3918
intro 3919
mp 3410 1260 1260
intro 3921
intro 3922
mp 3412 1260 3923
intro 3924
dne 3925
mp 3410 3920 3926
intro 3927
mp 3404 1260 1260
intro 3929
intro 3930
mp 3412 1260 3931
intro 3932
dne 3933
mp 3404 3928 3934
intro 3935
mp 3413 1260 1260
intro 3937
intro 3938
mp 3415 1260 3939
intro 3940
dne 3941
mp 3413 3936 3942
intro 3943
mp 476 1260 1260
intro 3945
intro 3946
mp 3415 1260 3947
intro 3948
dne 3949
mp 476 3944 3950
intro 3951
mp 3416 3952 1260
mp 3452 1260 3953
intro 3954
gen 3955
mp 3418 3435 3956
intro 3957
dne 3958
gen 3959
gen 3960
gen 3961
gen 3962
mp 887 3401 3963
intro 3964
= 169 127
imp 3966 89
all 3967
imp 3968 89
imp 870 3622
imp 3969 3970
all 3971
all 3972
imp 3973 89
all 3974
imp 3975 89
imp 511 3976
all 3977
= 25 17
imp 3979 89
all 3980
imp 3981 89
spec 3977 5 1260
spec 92 5 1260
mp 3982 3983 3984
intro 3985
= 169 418
imp 3987 89
all 3988
imp 3989 89
imp 3990 3970
all 3991
all 3992
imp 3993 89
all 3994
imp 3995 89
imp 614 3996
imp 3977 3997
all 3998
= 2 17
imp 4000 89
all 4001
imp 4002 89
= 169 0
imp 4004 89
all 4005
imp 4006 89
imp 4007 823
all 4008
all 4009
imp 4010 89
all 4011
imp 4012 89
imp 4003 4013
ind 3977
= 0 393
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 382 4020
imp 4021 89
imp 2234 4022
imp 4007 4023
all 4024
all 4025
spec 4011 0 1260
= 169 17
imp 4028 89
all 4029
imp 4030 89
spec 181 5 1260
= 837 0
imp 4033 89
all 4034
imp 4035 89
= 837 5
imp 4037 89
all 4038
imp 4039 89
imp 97 4040
imp 4036 4041
= 735 17
imp 4043 89
all 4044
imp 4045 89
imp 108 2898
imp 4046 4047
all 4048
spec 125 6 1260
spec 4049 0 4050
spec 4042 5 4051
mp 4007 4052 1260
spec 97 5 1260
mp 4003 4053 4054
mp 4031 4032 4055
intro 4056
dne 4057
intro 4058
intro 4059
gen 4060
gen 4061
mp 4026 4027 4062
intro 4063
intro 4064
mp 4014 4015 4065
mp 511 1260 1260
= 169 254
imp 4068 89
all 4069
imp 4070 89
imp 2840 709
imp 4071 4072
all 4073
all 4074
imp 4075 89
all 4076
imp 4077 89
= 426 3826
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 3825 4083
imp 4084 89
imp 4085 89
all 4086
imp 870 89
all 4088
imp 4089 89
= 255 393
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 382 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
all 4100
spec 410 244 1260
spec 4101 127 4102
spec 4090 5 4103
= 169 992
imp 4105 89
all 4106
imp 4107 89
imp 3505 3700
imp 4108 4109
all 4110
all 4111
imp 4112 89
all 4113
imp 4114 89
= 5 2628
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 2626 4120
imp 4121 89
imp 3849 3700
imp 855 4123
all 4124
all 4125
imp 4126 89
imp 4122 4127
imp 4128 89
imp 4129 89
all 4130
= 353 244
imp 4132 89
all 4133
imp 4134 89
= 59 419
imp 4136 89
all 4137
imp 4138 89
imp 3467 4139
imp 476 4140
all 4141
= 5 2690
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 2689 4147
imp 4148 89
= 419 2833
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 2831 4154
imp 4155 89
= 112 2833
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 2831 4161
imp 4162 89
imp 4156 4163
imp 3439 4164
all 4165
all 4166
imp 4167 89
imp 4149 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 3467 4173
imp 4142 4174
imp 4135 4175
= 353 419
imp 4177 89
all 4178
imp 4179 89
= 59 426
imp 4181 89
all 4182
imp 4183 89
imp 511 4184
imp 476 4185
all 4186
= 5 2583
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 2581 4192
imp 4193 89
= 426 3498
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 3496 4199
imp 4200 89
= 112 3498
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 3496 4206
imp 4207 89
imp 4201 4208
imp 687 4209
all 4210
all 4211
imp 4212 89
imp 4194 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 3638 4218
imp 4187 4219
imp 4180 4220
all 4221
= 272 695
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
imp 693 4227
imp 4228 89
imp 4229 709
imp 687 4230
all 4231
all 4232
imp 4233 89
imp 683 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 511 4239
imp 676 4240
imp 669 4241
all 4242
all 4243
spec 725 5 1260
spec 4244 112 4245
spec 4222 17 4246
spec 4176 1 4247
mp 552 4248 1260
= 8 426
imp 4250 89
all 4251
imp 4252 89
imp 4253 4139
imp 476 4254
spec 4255 1 1260
mp 476 4256 1260
= 128 419
imp 4258 89
all 4259
imp 4260 89
= 25 244
imp 4262 89
all 4263
imp 4264 89
imp 3463 108
imp 4265 4266
spec 125 1 1260
spec 124 112 4268
spec 4267 244 4269
mp 556 4270 1260
mp 4261 4271 1260
mp 3638 4257 4272
intro 4273
intro 4274
gen 4275
mp 563 4249 4276
= 3486 127
imp 4278 89
all 4279
imp 4280 89
= 25 272
imp 4282 89
all 4283
imp 4284 89
imp 3521 108
imp 4285 4286
spec 124 419 4268
spec 4287 112 4288
imp 2807 2966
= 8 255
imp 4291 89
all 4292
imp 4293 89
imp 2840 4294
all 4295
= 262 393
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 382 4301
imp 4302 89
= 8 262
imp 4304 89
all 4305
imp 4306 89
imp 4303 4307
all 4308
all 4309
spec 730 419 1260
spec 4310 244 4311
spec 4296 17 4312
spec 4290 1 4313
mp 4085 4314 1260
mp 4253 4289 4315
mp 4281 4316 1260
mp 556 4277 4317
= 169 1413
imp 4319 89
all 4320
imp 4321 89
imp 3794 4163
imp 4322 4323
all 4324
all 4325
imp 4326 89
all 4327
imp 4328 89
spec 4327 1 1260
= 5 244
imp 4331 89
= 837 426
imp 4333 89
all 4334
imp 4335 89
* 237 272
s 4337
= 7 4338
imp 4339 89
all 4340
imp 4341 89
* 1 4338
+ 4343 5
= 419 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4342 4349
imp 4350 89
= 127 4344
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 4342 4356
imp 4357 89
imp 4351 4358
imp 4336 4359
= 244 3498
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 3496 4365
imp 4366 89
imp 4201 4367
imp 3580 4368
all 4369
spec 4370 5 1260
spec 4360 1 4371
mp 855 4372 1260
* 237 262
s 4374
= 7 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 5
= 924 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
imp 4388 4351
imp 4336 4389
* 168 924
s 4391
= 7 4392
imp 4393 89
all 4394
imp 4395 89
* 1 4392
+ 4397 5
= 907 4398
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 4396 4403
imp 4404 89
imp 4405 4201
imp 3580 4406
all 4407
spec 4408 5 1260
spec 4390 1 4409
mp 855 4410 1260
mp 3505 4411 1260
mp 3849 4373 4412
intro 4413
= 25 419
imp 4415 89
all 4416
imp 4417 89
= 17 1
imp 4419 89
imp 4420 4040
imp 121 4421
spec 210 5 1260
spec 4422 244 4423
= 837 6
imp 4425 89
all 4426
imp 4427 89
imp 4428 121
spec 499 5 1260
spec 4429 244 4430
mp 4108 4431 1260
mp 4418 4424 4432
mp 4332 4433 1260
mp 855 4414 4434
mp 3700 1260 4435
intro 4436
* 6 272
s 4438
= 169 4439
imp 4440 89
all 4441
imp 4442 89
* 1 4439
+ 4444 17
= 127 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4443 4450
imp 4451 89
= 1 17
refl 5
law 4454
subst 4453 5 244 1260 4455
* 992 255
s 4457
= 7 4458
imp 4459 89
all 4460
imp 4461 89
* 1 4458
+ 4463 5
= 262 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4462 4469
imp 4470 89
= 127 1421
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 1419 4476
imp 4477 89
= 735 4458
imp 4479 89
all 4480
imp 4481 89
+ 4463 127
= 262 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
* 1413 262
s 4491
= 1611 4492
imp 4493 89
all 4494
imp 4495 89
* 1 4492
+ 4497 244
= 924 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4496 4503
imp 4504 89
= 7 4492
imp 4506 89
all 4507
imp 4508 89
+ 4497 5
= 924 4510
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 4509 4515
imp 4516 89
= 127 1
imp 4517 4518
imp 4505 4519
* 273 924
s 4521
= 169 4522
imp 4523 89
all 4524
imp 4525 89
* 1 4522
+ 4527 17
= 907 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
= 7 4522
imp 4536 89
all 4537
imp 4538 89
+ 4527 5
= 907 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4539 4545
imp 4546 89
imp 4547 104
imp 4535 4548
all 4549
* 237 907
s 4551
= 169 4552
imp 4553 89
all 4554
imp 4555 89
* 1 4552
+ 4557 17
= 914 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
imp 4556 4563
imp 4564 89
= 7 4552
imp 4566 89
all 4567
imp 4568 89
+ 4557 5
= 914 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
imp 4569 4575
imp 4576 89
imp 4577 104
imp 4565 4578
all 4579
all 4580
= 1545 246
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 243 4586
imp 4587 89
= 1545 789
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 788 4593
imp 4594 89
imp 4595 104
imp 4588 4596
all 4597
all 4598
all 4599
spec 802 255 1260
spec 4600 272 4601
spec 4581 244 4602
spec 4550 112 4603
spec 4520 1 4604
mp 4490 4605 1260
mp 4471 4606 1260
subst 4478 112 1 4607 1260
intro 4608
* 6 262
s 4610
= 169 4611
imp 4612 89
all 4613
imp 4614 89
* 1 4611
+ 4616 17
= 924 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
imp 4615 4622
imp 4623 89
= 1 419
refl 244
law 4626
subst 4625 244 5 4456 4627
subst 4624 5 244 4628 1260
mp 4471 4609 4629
subst 4452 244 5 4456 4630
mp 3700 1260 4631
intro 4632
mp 4332 4437 4633
intro 4634
dne 4635
intro 4636
intro 4637
gen 4638
gen 4639
mp 4112 4330 4640
intro 4641
intro 4642
mp 4126 1260 1260
intro 4644
intro 4645
mp 4128 1260 4646
intro 4647
dne 4648
mp 4126 4643 4649
intro 4650
mp 4122 1260 1260
intro 4652
intro 4653
mp 4128 1260 4654
intro 4655
dne 4656
mp 4122 4651 4657
intro 4658
mp 4129 4659 1260
mp 4329 1260 4660
intro 4661
gen 4662
mp 4131 4318 4663
intro 4664
dne 4665
mp 4115 1260 4666
intro 4667
gen 4668
mp 4087 4104 4669
intro 4670
dne 4671
mp 4078 1260 4672
intro 4673
gen 4674
mp 3975 4067 4675
intro 4676
dne 4677
intro 4678
= 25 168
imp 4680 89
all 4681
imp 4682 89
imp 186 108
imp 4683 4684
spec 124 193 4268
spec 4685 17 4686
spec 102 1 1260
mp 102 4687 4688
mp 614 4689 1260
mp 511 4679 4690
intro 4691
intro 4692
gen 4693
mp 3999 4066 4694
mp 3978 3986 4695
intro 4696
intro 4697
intro 4698
gen 4699
gen 4700
gen 4701
gen 4702
mp 836 3965 4703
intro 4704
+ 646 5
= 4706 244
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 788 4711
imp 4712 89
+ 646 17
= 4714 244
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 243 4719
imp 4720 89
* 2622 1
+ 4722 112
= 4723 419
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 2751 4728
imp 4729 89
+ 4722 5
= 4731 419
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 2811 4736
imp 4737 89
imp 4738 4419
imp 4730 4739
* 437 1
+ 4741 17
= 4742 426
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
imp 2689 4747
imp 4748 89
+ 4741 5
= 4750 426
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 441 4755
imp 4756 89
imp 4757 104
imp 4749 4758
all 4759
= 759 272
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
imp 758 4765
imp 4766 89
= 364 272
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 362 4772
imp 4773 89
imp 4774 104
imp 4767 4775
all 4776
all 4777
spec 778 127 1260
spec 4778 377 4779
spec 4760 5 4780
spec 4740 1 4781
imp 2819 4738
* 689 1
+ 4784 5
= 4785 426
imp 4786 89
all 4787
imp 4788 89
imp 4789 89
imp 693 4790
imp 4791 89
imp 702 4792
all 4793
= 272 393
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
imp 382 4799
imp 4800 89
= 384 272
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
imp 382 4806
imp 4807 89
imp 4801 4808
all 4809
all 4810
spec 783 127 1260
spec 4811 112 4812
spec 4794 17 4813
spec 4783 5 4814
mp 253 4815 1260
mp 4721 4782 4816
spec 4783 1 4814
mp 796 4818 1260
mp 4713 4817 4819
intro 4820
intro 4821
gen 4822
gen 4823
gen 4824
gen 4825
gen 4826
mp 803 4705 4827
intro 4828
mp 382 1260 1260
intro 4830
intro 4831
mp 399 1260 4832
intro 4833
dne 4834
mp 382 1260 4835
mp 397 1260 1260
intro 4837
intro 4838
mp 399 1260 4839
intro 4840
dne 4841
spec 4716 1 1260
* 239 5
+ 4844 17
= 4845 1
= 1 244
refl 127
law 4848
subst 4847 127 393 1260 4849
= 4845 42
= 646 245
spec 66 378 1260
spec 4852 1 4853
refl 384
law 4855
subst 4851 383 392 4854 4856
subst 4846 393 127 4850 4857
mp 385 4843 4858
intro 4859
mp 4718 1260 4860
intro 4861
gen 4862
mp 396 4842 4863
intro 4864
dne 4865
mp 388 4836 4866
intro 4867
intro 4868
gen 4869
gen 4870
gen 4871
gen 4872
mp 784 4829 4873
intro 4874
imp 745 89
all 4876
= 112 17
+ 740 17
= 741 4879
+ 1 127
= 4881 3754
= 127 112
imp 4882 4883
+ 1 244
= 4885 13
= 244 5
imp 4886 4887
all 4888
spec 46 112 1260
spec 4889 17 4890
spec 4884 740 4891
* 254 17
+ 4893 127
= 4894 1
= 419 1
* 254 1
+ 4897 112
+ 4893 112
= 4898 4899
imp 511 4419
imp 121 4901
spec 214 5 1260
spec 4902 1 4903
= 837 254
imp 4905 89
all 4906
imp 4907 89
= 735 992
imp 4909 89
all 4910
imp 4911 89
+ 888 112
= 4913 419
+ 4897 127
= 4915 419
imp 4916 204
imp 4914 4917
imp 4912 4918
= 1611 1413
imp 4920 89
all 4921
imp 4922 89
+ 1612 127
= 4924 426
* 992 1
+ 4926 244
= 4927 426
imp 4928 204
imp 4925 4929
imp 4923 4930
all 4931
= 3763 273
imp 4933 89
all 4934
imp 4935 89
+ 1696 244
= 4937 272
* 1413 1
+ 4939 17
= 4940 272
imp 4941 204
imp 4938 4942
imp 4936 4943
all 4944
all 4945
= 735 1204
imp 4947 89
all 4948
imp 4949 89
* 273 5
+ 4951 112
= 4952 255
* 273 1
+ 4954 17
= 4955 255
imp 4956 204
imp 4953 4957
imp 4950 4958
all 4959
all 4960
all 4961
= 741 262
= 744 262
imp 4964 204
imp 4963 4965
imp 739 4966
all 4967
all 4968
all 4969
all 4970
spec 753 244 1260
spec 4971 127 4972
spec 4962 17 4973
spec 4946 112 4974
spec 4932 1 4975
spec 4919 5 4976
mp 4908 4977 1260
mp 745 4978 1260
mp 742 4979 1260
mp 108 4904 4980
= 1611 992
imp 4982 89
all 4983
imp 4984 89
= 4894 419
= 4898 419
imp 4987 511
imp 4986 4988
imp 4985 4989
= 3763 1413
imp 4991 89
all 4992
imp 4993 89
+ 1612 244
= 4995 426
+ 4926 127
= 4997 426
imp 4998 204
imp 4996 4999
imp 4994 5000
all 5001
= 3152 273
imp 5003 89
all 5004
imp 5005 89
+ 1696 419
= 5007 272
imp 5008 4942
imp 5006 5009
all 5010
all 5011
spec 4962 112 4973
spec 5012 17 5013
spec 5002 5 5014
spec 4990 1 5015
mp 739 5016 1260
mp 742 5017 1260
mp 745 5018 1260
mp 204 4981 5019
subst 4453 5 1 5020 4455
subst 3017 1 5 5021 3019
refl 4879
law 5023
subst 4900 5 1 5022 5024
= 1 4913
refl 744
law 5027
subst 5026 744 244 1260 5028
subst 4896 744 4879 5025 5029
subst 4895 244 4879 5030 1260
mp 4880 4892 5031
mp 4878 1260 5032
intro 5033
gen 5034
mp 4877 1260 5035
intro 5036
dne 5037
mp 37 1260 5038
intro 5039
gen 5040
mp 762 1260 5041
intro 5042
dne 5043
intro 5044
mp 770 1260 1260
intro 5046
intro 5047
mp 772 1260 5048
intro 5049
dne 5050
mp 770 5045 5051
intro 5052
mp 362 1260 1260
intro 5054
intro 5055
mp 772 1260 5056
intro 5057
dne 5058
mp 362 5053 5059
intro 5060
mp 773 5061 1260
intro 5062
mp 763 1260 1260
intro 5064
intro 5065
mp 765 1260 5066
intro 5067
dne 5068
mp 763 5063 5069
intro 5070
mp 758 1260 1260
intro 5072
intro 5073
mp 765 1260 5074
intro 5075
dne 5076
mp 758 5071 5077
intro 5078
mp 766 5079 1260
intro 5080
intro 5081
gen 5082
gen 5083
gen 5084
gen 5085
mp 779 4875 5086
intro 5087
s 4894
+ 5089 1
= 5090 4894
imp 5091 89
all 5092
imp 5093 89
spec 181 741 1260
+ 4913 1
= 5096 4894
imp 5097 89
all 5098
imp 5099 89
= 5090 4913
imp 5101 89
all 5102
imp 5103 89
* 992 112
+ 5105 244
s 5106
+ 5107 1
* 992 17
+ 5109 127
= 5108 5110
imp 5111 89
all 5112
imp 5113 89
+ 5110 1
= 5115 5
imp 5116 89
all 5117
imp 5118 89
= 5108 5
imp 5120 89
all 5121
imp 5122 89
imp 5119 5123
imp 5114 5124
* 1413 127
+ 5126 419
s 5127
+ 5128 1
= 5129 17
imp 5130 89
all 5131
imp 5132 89
= 5129 5
imp 5134 89
all 5135
imp 5136 89
imp 108 5137
imp 5133 5138
all 5139
s 741
spec 125 5141 1260
spec 5140 744 5142
spec 5125 741 5143
+ 4893 254
+ 5145 1
= 5146 4913
imp 5147 89
all 5148
imp 5149 89
= 5090 5145
imp 5151 89
all 5152
imp 5153 89
+ 5105 992
= 5108 5155
imp 5156 89
all 5157
imp 5158 89
+ 5155 1
= 5160 5
imp 5161 89
all 5162
imp 5163 89
imp 5164 5123
imp 5159 5165
+ 740 418
spec 5140 5167 5142
spec 5166 744 5168
+ 4893 418
+ 5170 1
= 5171 5145
imp 5172 89
all 5173
imp 5174 89
= 5090 5170
imp 5176 89
all 5177
imp 5178 89
+ 5105 254
= 5108 5180
imp 5181 89
all 5182
imp 5183 89
+ 5180 1
= 5185 5
imp 5186 89
all 5187
imp 5188 89
imp 5189 5123
imp 5184 5190
+ 740 237
spec 5140 5192 5142
spec 5191 5167 5193
= 5141 5192
= 5089 1
imp 5196 5123
spec 110 5141 1260
spec 5197 5192 5198
= 1 5170
addS 740 112
law 5201
refl 5192
law 5203
subst 5200 5192 5141 5202 5204
mp 5195 5199 5205
mp 5179 5194 5206
+ 4893 1
= 5208 4893
imp 5209 89
all 5210
imp 5211 89
+ 5105 1
= 5213 5105
imp 5214 89
all 5215
imp 5216 89
= 1611 5
imp 5218 89
all 5219
imp 5220 89
+ 5105 5
= 5185 5222
imp 5223 89
all 5224
imp 5225 89
imp 5221 5226
imp 5217 5227
+ 5126 1
= 5229 5126
imp 5230 89
all 5231
imp 5232 89
+ 5126 17
+ 5234 1
+ 5126 5
= 5235 5236
imp 5237 89
all 5238
imp 5239 89
imp 108 5240
imp 5233 5241
all 5242
* 273 244
+ 5244 1
= 5245 112
imp 5246 89
all 5247
imp 5248 89
+ 5244 17
+ 5250 1
= 5251 135
imp 5252 89
all 5253
imp 5254 89
imp 108 5255
imp 5249 5256
all 5257
all 5258
spec 144 740 1260
spec 5259 740 5260
spec 5243 237 5261
spec 5228 418 5262
spec 92 740 1260
mp 5212 5263 5264
mp 739 5265 1260
mp 5175 5207 5266
mp 5154 5169 5267
+ 888 1
= 5269 4913
imp 5270 89
all 5271
imp 5272 89
= 5146 888
imp 5274 89
all 5275
imp 5276 89
= 5160 5109
imp 5278 89
all 5279
imp 5280 89
+ 5109 1
= 5282 5
imp 5283 89
all 5284
imp 5285 89
imp 5286 5164
imp 5281 5287
+ 5126 1413
+ 5289 1
= 5290 17
imp 5291 89
all 5292
imp 5293 89
= 5290 5
imp 5295 89
all 5296
imp 5297 89
imp 108 5298
imp 5294 5299
all 5300
spec 125 5167 1260
spec 5301 743 5302
spec 5288 744 5303
* 254 168
+ 5305 1
= 5306 888
imp 5307 89
all 5308
imp 5309 89
= 5146 5305
imp 5311 89
all 5312
imp 5313 89
* 992 237
= 5160 5315
imp 5316 89
all 5317
imp 5318 89
+ 5315 1
= 5320 5
imp 5321 89
all 5322
imp 5323 89
imp 5324 5164
imp 5319 5325
* 418 6
spec 5301 5327 5302
spec 5326 743 5328
= 5167 5327
= 5145 1
imp 5331 5164
spec 110 5167 1260
spec 5332 5327 5333
= 1 5305
mulS 418 5
law 5336
refl 5327
law 5338
subst 5335 5327 5167 5337 5339
mp 5330 5334 5340
mp 5314 5329 5341
= 1611 254
imp 5343 89
all 5344
imp 5345 89
= 3763 992
imp 5347 89
all 5348
imp 5349 89
= 5320 1612
imp 5351 89
all 5352
imp 5353 89
imp 4040 5354
imp 5350 5355
= 3152 1413
imp 5357 89
all 5358
imp 5359 89
* 1413 17
+ 5361 1
= 5362 1696
imp 5363 89
all 5364
imp 5365 89
imp 108 5366
imp 5360 5367
all 5368
= 3021 112
imp 5370 89
all 5371
imp 5372 89
+ 3153 1
= 5374 148
imp 5375 89
all 5376
imp 5377 89
imp 108 5378
imp 5373 5379
all 5380
all 5381
spec 157 418 1260
spec 5382 418 5383
spec 5369 6 5384
spec 5356 1 5385
spec 92 418 1260
mp 5346 5386 5387
mp 186 5388 1260
mp 5310 5342 5389
mp 5277 5304 5390
= 744 744
spec 5271 17 1260
mp 5392 5393 5028
intro 5394
mp 5273 5391 5395
mp 5150 5268 5396
mp 5104 5144 5397
= 744 741
= 4913 1
imp 5400 5119
spec 110 744 1260
spec 5401 741 5402
= 1 4894
refl 741
law 5405
subst 5404 741 244 1260 5406
subst 5400 244 741 5407 1260
mp 5399 5403 5408
mp 5100 5398 5409
mp 5094 5095 5410
intro 5411
imp 204 89
spec 733 1 1260
spec 732 5 5414
mp 5413 5415 1260
mp 186 5412 5416
intro 5417
dne 5418
intro 5419
intro 5420
intro 5421
gen 5422
gen 5423
gen 5424
gen 5425
gen 5426
gen 5427
mp 754 5088 5428
intro 5429
imp 3017 89
spec 209 5 2967
imp 519 511
spec 206 5 1260
spec 5433 1 5434
mp 200 5435 1260
mp 204 5432 5436
imp 4419 121
spec 110 5 1260
spec 5438 1 5439
subst 3017 1 5 1260 3019
mp 104 5440 5441
mp 108 1260 5442
intro 5443
mp 5431 5437 5444
intro 5445
gen 5446
gen 5447
mp 734 5430 5448
intro 5449
+ 5 392
= 5451 127
spec 4263 392 1260
* 5 239
+ 17 5454
= 5455 1
= 25 42
spec 15 5 1260
spec 5457 392 5458
subst 5456 393 127 4850 5459
mp 5452 5453 5460
intro 5461
mp 4265 1260 5462
intro 5463
gen 5464
mp 396 4842 5465
intro 5466
dne 5467
intro 5468
gen 5469
gen 5470
gen 5471
gen 5472
mp 731 5450 5473
intro 5474
= 7 127
imp 5476 89
all 5477
imp 5478 89
* 6 244
s 5480
* 5481 1
* 2622 17
s 5483
= 5482 5484
imp 5485 89
all 5486
imp 5487 89
imp 5479 5488
all 5489
imp 5490 89
all 5491
imp 204 560
imp 476 5493
all 5494
* 6 419
s 5496
* 5497 1
* 2532 17
s 5499
= 5498 5500
imp 5501 89
all 5502
imp 5503 89
imp 614 5504
all 5505
imp 5506 89
all 5507
imp 5508 89
imp 5495 5509
imp 552 5510
spec 631 17 1260
spec 5511 5 5512
mp 669 5513 1260
mp 676 5514 1260
= 5 2752
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
imp 2751 5520
imp 5521 89
imp 870 3700
imp 855 5523
all 5524
all 5525
imp 5526 89
imp 5522 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
s 4844
* 238 244
+ 5534 17
* 5533 5535
+ 244 5536
= 5537 246
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 243 5542
imp 5543 89
* 437 112
s 5545
* 436 426
+ 5547 127
* 5546 5548
+ 426 5549
= 5550 695
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 693 5555
imp 5556 89
imp 702 5557
imp 687 5558
all 5559
all 5560
imp 5561 89
imp 5544 5562
imp 5563 89
s 383
* 377 127
+ 5566 5
* 5565 5567
+ 127 5568
spec 5530 5569 1260
= 25 238
imp 5571 89
all 5572
imp 5573 89
imp 121 4428
spec 175 5 1260
spec 5575 377 5576
= 128 238
imp 5578 89
all 5579
imp 5580 89
= 25 127
imp 5582 89
all 5583
imp 5584 89
= 113 244
imp 5586 89
all 5587
imp 5588 89
imp 3463 121
imp 5589 5590
= 128 17
imp 5592 89
all 5593
imp 5594 89
imp 108 807
imp 5595 5596
all 5597
spec 125 5 1260
spec 5598 112 5599
spec 5591 377 5600
mp 5585 5601 1260
+ 2490 1
= 5603 238
imp 5604 89
all 5605
imp 5606 89
= 128 2490
imp 5608 89
all 5609
imp 5610 89
* 51 244
= 3459 5612
imp 5613 89
all 5614
imp 5615 89
+ 5612 1
= 5617 5
imp 5618 89
all 5619
imp 5620 89
imp 5621 3463
imp 5616 5622
= 3471 17
imp 5624 89
all 5625
imp 5626 89
imp 108 3475
imp 5627 5628
all 5629
spec 125 112 1260
spec 5630 2467 5631
spec 5623 377 5632
= 112 2467
imp 4518 3463
spec 110 112 1260
spec 5635 2467 5636
= 1 2490
spec 56 112 1260
refl 2467
law 5640
subst 5638 2467 112 5639 5641
mp 5634 5637 5642
mp 5611 5633 5643
= 128 127
imp 5645 89
all 5646
imp 5647 89
= 353 237
imp 5649 89
all 5650
imp 5651 89
= 353 418
imp 5653 89
all 5654
imp 5655 89
= 5617 740
imp 5657 89
all 5658
imp 5659 89
imp 3463 5660
imp 5656 5661
= 353 254
imp 5663 89
all 5664
imp 5665 89
+ 2505 1
= 5667 888
imp 5668 89
all 5669
imp 5670 89
imp 108 5671
imp 5666 5672
all 5673
= 5667 148
imp 5675 89
all 5676
imp 5677 89
imp 108 5678
imp 669 5679
all 5680
all 5681
spec 157 51 1260
spec 5682 168 5683
spec 5674 112 5684
spec 5662 112 5685
spec 357 17 1260
mp 5652 5686 5687
spec 92 112 1260
mp 5648 5688 5689
mp 5607 5644 5690
mp 5581 5602 5691
mp 5574 5577 5692
mp 243 1260 5693
* 1 5567
+ 5695 127
* 5696 378
+ 5697 5
= 5569 5698
spec 5539 5696 1260
s 646
* 5701 5535
+ 244 5702
* 1 5535
+ 5704 244
* 5705 239
+ 5706 17
= 5703 5707
s 4722
* 2621 419
+ 5710 5
* 5709 5711
+ 419 5712
* 1 5711
+ 5714 419
* 5715 2622
+ 5716 5
= 5713 5717
all 5718
s 4741
* 436 17
+ 5721 5
* 5720 5722
+ 17 5723
* 1 5722
+ 5725 17
* 5726 437
+ 5727 5
= 5724 5728
all 5729
all 5730
spec 644 377 1260
spec 5731 127 5732
spec 5719 5 5733
spec 5708 1 5734
mp 5699 5700 5735
intro 5736
mp 5541 5694 5737
intro 5738
mp 5544 1260 5739
= 4784 5549
imp 5741 89
all 5742
imp 5743 89
* 2577 1
= 5745 5
imp 5746 89
all 5747
imp 5748 89
+ 272 5
= 5750 2583
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 2581 5755
imp 5756 89
imp 5749 5757
imp 2590 5758
+ 5710 112
* 5484 5760
* 1399 1
= 5762 5
imp 5763 89
all 5764
imp 5765 89
+ 255 5
= 5767 1405
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 1403 5772
imp 5773 89
imp 5766 5774
imp 1412 5775
all 5776
= 169 3857
imp 5778 89
all 5779
imp 5780 89
+ 3862 17
= 262 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5781 5787
imp 5788 89
* 3857 1
= 5790 5
imp 5791 89
all 5792
imp 5793 89
+ 262 5
= 5795 5782
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5781 5800
imp 5801 89
imp 5794 5802
imp 5789 5803
all 5804
all 5805
= 924 246
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 243 5811
imp 5812 89
+ 924 5
= 5814 246
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 243 5819
imp 5820 89
imp 650 5821
imp 5813 5822
all 5823
all 5824
all 5825
spec 664 419 1260
spec 5826 244 5827
spec 5806 5 5828
spec 5777 1 5829
spec 5759 5761 5830
mp 702 5831 1260
= 4784 5546
imp 5833 89
all 5834
imp 5835 89
* 994 127
s 5837
= 5745 5838
imp 5839 89
all 5840
imp 5841 89
* 5838 5
= 5745 5843
imp 5844 89
all 5845
imp 5846 89
imp 5842 5847
= 5762 17
imp 5849 89
all 5850
imp 5851 89
= 5762 69
imp 5853 89
all 5854
imp 5855 89
imp 5852 5856
all 5857
spec 496 5481 1260
spec 5858 5484 5859
spec 5848 5760 5860
* 6 426
s 5862
* 5863 1
= 5864 5838
imp 5865 89
all 5866
imp 5867 89
imp 906 5868
spec 5869 5 1260
mp 687 5870 1260
mp 5836 5861 5871
mp 5744 5832 5872
intro 5873
intro 5874
gen 5875
gen 5876
mp 5561 5740 5877
intro 5878
mp 5564 5570 5879
intro 5880
mp 5532 1260 5881
intro 5882
gen 5883
mp 5492 5515 5884
intro 5885
dne 5886
intro 5887
intro 5888
intro 5889
gen 5890
gen 5891
gen 5892
gen 5893
mp 726 5475 5894
intro 5895
mp 243 1260 1260
intro 5897
intro 5898
mp 252 1260 5899
intro 5900
dne 5901
mp 243 1260 5902
mp 250 1260 1260
intro 5904
intro 5905
mp 252 1260 5906
intro 5907
dne 5908
+ 419 17
= 5910 2752
imp 5911 89
all 5912
imp 5913 89
= 4722 17
imp 5915 89
all 5916
+ 426 112
+ 442 127
= 5918 5919
imp 5920 89
all 5921
imp 5922 89
* 8 2622
+ 5924 112
= 5910 5925
spec 5921 8 1260
* 18 437
+ 5928 127
= 3754 5929
* 5 2622
+ 5931 112
refl 419
law 5933
subst 2529 419 5932 1260 5934
* 17 437
+ 5936 127
+ 5937 1
= 5938 5929
= 1 112
* 437 5
= 1 5941
refl 4722
law 5943
subst 5942 4722 17 1260 5944
refl 17
law 5946
subst 5940 17 4722 5945 5947
+ 5937 5941
= 5949 1
* 127 244
* 1 5951
* 1 244
* 5 5951
* 5 244
+ 5955 112
+ 5954 5956
+ 5 5957
+ 5953 5958
+ 5952 5959
+ 1 5960
= 1 5929
= 5929 1
+ 5954 5955
+ 5 5964
+ 5953 5965
+ 5952 5966
+ 1 5967
+ 5968 112
* 244 419
* 5 5970
* 5 419
* 17 5970
* 17 419
+ 5973 5974
+ 17 5975
+ 5972 5976
+ 5971 5977
+ 5 5978
+ 5979 127
= 5980 1
+ 5967 112
+ 1 5982
+ 5978 127
+ 5 5984
= 5985 8
= 5984 1
+ 5966 112
+ 5952 5988
+ 5977 127
+ 5971 5990
+ 5971 1
= 5991 5992
= 5990 1
+ 5965 112
+ 5953 5995
+ 5976 127
+ 5972 5997
+ 5972 1
= 5998 5999
= 5997 1
+ 5964 112
+ 5 6002
+ 5975 127
+ 17 6004
= 6005 25
+ 5975 1
+ 5974 1
+ 5973 6008
= 6007 6009
* 419 426
* 112 6011
+ 6012 5
+ 6013 1
+ 6012 8
= 6014 6015
all 6016
spec 23 5954 1260
spec 6017 5955 6018
spec 6010 112 6019
refl 6003
law 6021
subst 6006 6002 5957 6020 6022
+ 5976 1
+ 17 6007
= 6024 6025
+ 112 8
= 159 6027
all 6028
spec 23 5 1260
spec 6029 5964 6030
spec 6026 112 6031
subst 6001 6003 5958 6023 6032
refl 5996
law 6034
subst 6000 5995 5958 6033 6035
+ 5977 1
+ 5972 6024
= 6037 6038
* 17 426
+ 6040 5
+ 6041 1
+ 6040 8
= 6042 6043
all 6044
spec 23 5953 1260
spec 6045 5965 6046
spec 6039 112 6047
subst 5994 5996 5959 6036 6048
refl 5989
law 6050
subst 5993 5988 5959 6049 6051
+ 5978 1
+ 5971 6037
= 6053 6054
* 17 6011
+ 6056 5
+ 6057 1
+ 6056 8
= 6058 6059
all 6060
spec 23 5952 1260
spec 6061 5966 6062
spec 6055 112 6063
subst 5987 5989 5960 6052 6064
refl 5983
law 6066
subst 5986 5982 5960 6065 6067
+ 5979 1
+ 5 6053
= 6069 6070
spec 23 1 1260
spec 22 5967 6072
spec 6071 112 6073
subst 5981 5983 5961 6068 6074
= 5929 4881
= 5928 1
+ 5951 244
+ 51 6078
* 13 6079
+ 5970 419
+ 51 6081
* 289 6082
= 6083 1
+ 5952 5953
+ 1 6085
+ 6086 5965
+ 5971 5972
+ 5 6088
+ 6089 5976
= 6090 1
+ 6085 5965
+ 1 6092
+ 6088 5976
+ 5 6094
= 6095 8
+ 6088 1
+ 5971 5999
= 6097 6098
spec 6061 5953 6062
spec 6099 5965 6100
refl 6093
law 6102
subst 6096 6092 5967 6101 6103
+ 6089 1
+ 5 6097
= 6105 6106
spec 22 6085 6072
spec 6107 5965 6108
subst 6091 6093 5968 6104 6109
* 1 6079
* 5 6079
+ 6111 6112
* 5 6082
* 17 6082
+ 6114 6115
= 6116 1
+ 6086 6112
+ 6089 6115
= 6119 6105
= 6115 1
* 5 51
* 5 6078
+ 6122 6123
* 17 51
* 17 6081
+ 6125 6126
= 6127 1
+ 5 6123
+ 17 6126
= 6130 25
+ 5970 1
* 17 6132
+ 5973 70
= 6133 6134
* 112 8
+ 148 485
= 6136 6137
all 6138
spec 74 5 1260
spec 6139 5951 6140
spec 6135 244 6141
refl 6129
law 6143
subst 6131 6123 5964 6142 6144
+ 1 6126
= 6127 6146
spec 53 5 1260
refl 6124
law 6149
subst 6147 6122 5 6148 6150
subst 6128 6129 5965 6145 6151
* 17 353
+ 6125 70
= 6153 6154
spec 6139 51 6140
spec 6155 6078 6156
subst 6121 6124 5965 6152 6157
refl 6118
law 6159
subst 6120 6112 5965 6158 6160
+ 1 6115
= 6116 6162
= 6114 1
* 1 6078
+ 52 6165
* 5 6081
+ 6122 6167
= 6168 1
+ 1 6165
+ 5 6167
= 6171 8
* 5 6132
+ 5971 59
= 6173 6174
spec 74 1 1260
spec 73 5951 6176
spec 6175 244 6177
refl 6170
law 6179
subst 6172 6165 6085 6178 6180
+ 1 6167
= 6168 6182
spec 53 1 1260
refl 6166
law 6185
subst 6183 52 1 6184 6186
subst 6169 6170 6086 6181 6187
* 5 353
+ 6122 59
= 6189 6190
spec 73 51 6176
spec 6191 6078 6192
subst 6164 6166 6086 6188 6193
refl 6113
law 6195
subst 6163 6111 6086 6194 6196
subst 6117 6118 6087 6161 6197
* 289 1
+ 59 70
= 6199 6200
spec 80 1 1260
spec 79 5 6202
spec 6201 6079 6203
subst 6084 6113 6087 6198 6204
subst 6084 6087 5968 6110 6205
* 13 2622
* 289 437
= 6208 6199
= 437 1
+ 6078 51
+ 6081 51
= 6212 1
+ 51 244
+ 5951 6214
+ 5970 353
+ 51 6132
= 6216 6217
+ 6011 8
+ 6011 1
+ 5 6220
= 6219 6221
all 6222
spec 34 5951 1260
spec 6223 51 6224
spec 6218 244 6225
+ 244 51
+ 5951 6227
+ 419 51
+ 5970 6229
= 6230 6132
+ 1 419
= 3471 6232
spec 15 244 1260
spec 6233 51 6234
refl 6228
law 6236
subst 6231 6227 6214 6235 6237
+ 6081 1
+ 5970 3471
= 6239 6240
+ 6011 5
+ 6242 1
= 6243 6219
all 6244
spec 23 5951 1260
spec 6245 244 6246
spec 6241 51 6247
subst 6213 6228 6215 6238 6248
subst 6213 6215 6079 6226 6249
s 6078
= 1 6212
+ 6078 0
s 6253
+ 6081 0
s 6255
= 6256 193
add0 6078
law 6258
refl 6254
law 6260
subst 6257 6253 6078 6259 6261
addS 6078 0
law 6263
subst 6213 6254 6251 6262 6264
refl 6211
law 6266
subst 6252 6211 6251 6265 6267
= 437 193
= 436 1
+ 51 127
* 6271 244
* 6214 419
= 6273 1
+ 244 5951
spec 6233 5951 6234
+ 5612 5951
* 51 419
+ 6278 5970
+ 1 5970
= 6279 6280
spec 56 244 1260
refl 6277
law 6283
subst 6281 5612 244 6282 6284
* 6214 1
* 244 1
+ 55 6287
= 6286 6288
+ 51 5
* 6290 1
+ 55 59
= 6291 6292
all 6293
spec 80 51 1260
spec 6294 127 6295
spec 6289 244 6296
subst 6274 6277 6275 6285 6297
subst 6274 6275 6078 6276 6298
* 1 419
= 436 6300
= 254 1
+ 127 51
= 3459 4885
spec 15 127 1260
spec 6304 51 6305
= 1 6227
= 6227 1
+ 127 0
s 6309
+ 244 0
s 6311
= 6312 193
add0 127
law 6314
refl 6310
law 6316
subst 6313 6309 127 6315 6317
addS 127 0
law 6319
subst 6308 6310 418 6318 6320
refl 6303
law 6322
subst 6307 6303 418 6321 6323
subst 6302 6303 6271 6306 6324
refl 2621
law 6326
subst 6301 418 6271 6325 6327
subst 6270 6272 6078 6299 6328
refl 2622
law 6330
subst 6269 2621 6078 6329 6331
subst 6210 6251 6211 6268 6332
subst 6210 6211 6079 6250 6333
refl 6207
law 6335
subst 6209 2622 6079 6334 6336
= 5928 442
spec 5457 1 5458
refl 5924
law 6340
subst 6338 8 13 6339 6341
subst 6077 6207 6080 6337 6342
subst 6077 6080 5968 6206 6343
refl 5925
law 6345
subst 6076 5924 5968 6344 6346
subst 5963 5969 5961 6075 6347
subst 5962 5925 5961 6348 6346
+ 5958 6086
+ 5974 127
+ 5973 6351
+ 17 6352
+ 6353 6089
= 6354 1
+ 5953 5957
+ 5952 6356
+ 1 6357
+ 5 6358
+ 5972 6352
+ 5971 6360
+ 5 6361
+ 17 6362
= 6363 1
+ 5 6357
+ 1 6365
+ 17 6361
+ 5 6367
= 6368 8
= 6367 1
+ 5 6356
+ 5952 6371
+ 17 6360
+ 5971 6373
= 6374 5992
+ 17 5999
+ 5972 25
= 6376 6377
+ 5 113
= 6027 6379
all 6380
spec 34 5 1260
spec 6381 5953 6382
spec 6378 5957 6383
refl 6372
law 6385
subst 6375 6371 5959 6384 6386
+ 17 5992
+ 5971 25
= 6388 6389
spec 6381 5952 6382
spec 6390 6356 6391
subst 6370 6372 5960 6387 6392
refl 6366
law 6394
subst 6369 6365 5960 6393 6395
spec 6381 1 6382
spec 32 6357 6397
subst 6364 6366 5961 6396 6398
+ 5957 6086
+ 5 6400
+ 6352 6089
+ 17 6402
= 6403 25
= 6402 1
+ 5953 5956
+ 5952 6406
+ 1 6407
+ 5954 6408
+ 5972 6351
+ 5971 6410
+ 5 6411
+ 5973 6412
= 6413 1
+ 5954 6407
+ 1 6415
+ 5973 6411
+ 5 6417
= 6418 8
= 6417 1
+ 5954 6406
+ 5952 6421
+ 5973 6410
+ 5971 6423
= 6424 5992
+ 5973 5999
+ 5973 1
+ 5972 6427
= 6426 6428
+ 6012 1
+ 5 6430
= 6015 6431
all 6432
spec 34 5954 1260
spec 6433 5953 6434
spec 6429 5956 6435
refl 6422
law 6437
subst 6425 6421 6356 6436 6438
+ 5973 5992
+ 5971 6427
= 6440 6441
spec 6433 5952 6434
spec 6442 6406 6443
subst 6420 6422 6357 6439 6444
refl 6416
law 6446
subst 6419 6415 6357 6445 6447
+ 5973 8
+ 5 6427
= 6449 6450
spec 6433 1 6434
spec 6451 6407 6452
subst 6414 6416 6358 6448 6453
+ 5956 6086
+ 5954 6455
+ 6351 6089
+ 5973 6457
= 6458 6427
= 6457 1
+ 5953 112
+ 5952 6461
+ 1 6462
+ 5955 6463
+ 5972 127
+ 5971 6465
+ 5 6466
+ 5974 6467
= 6468 1
+ 5955 6462
+ 1 6470
+ 5974 6466
+ 5 6472
= 6473 8
= 6472 1
+ 5955 6461
+ 5952 6476
+ 5974 6465
+ 5971 6478
= 6479 5992
+ 5974 5999
+ 5972 6008
= 6481 6482
* 112 426
+ 6484 8
+ 6484 1
+ 5 6486
= 6485 6487
all 6488
spec 34 5955 1260
spec 6489 5953 6490
spec 6483 112 6491
refl 6477
law 6493
subst 6480 6476 6406 6492 6494
+ 5974 5992
+ 5971 6008
= 6496 6497
spec 6489 5952 6490
spec 6498 6461 6499
subst 6475 6477 6407 6495 6500
refl 6471
law 6502
subst 6474 6470 6407 6501 6503
+ 5974 8
+ 5 6008
= 6505 6506
spec 6489 1 6490
spec 6507 6462 6508
subst 6469 6471 6408 6504 6509
+ 112 6086
+ 5955 6511
+ 127 6089
+ 5974 6513
= 6514 6008
= 6513 1
+ 112 6085
+ 1 6517
+ 127 6088
+ 5 6519
= 6520 8
= 6519 1
+ 112 5953
+ 5952 6523
+ 127 5972
+ 5971 6525
= 6526 5992
= 128 4881
spec 15 112 1260
spec 6528 5953 6529
refl 6524
law 6531
subst 6527 6523 6461 6530 6532
+ 127 5992
+ 5971 128
= 6534 6535
+ 244 8
+ 5 3459
= 6537 6538
all 6539
spec 34 112 1260
spec 6540 5952 6541
spec 6536 5953 6542
subst 6522 6524 6462 6533 6543
refl 6518
law 6545
subst 6521 6517 6462 6544 6546
+ 127 8
+ 5 128
= 6548 6549
spec 6540 1 6541
spec 6550 6085 6551
subst 6516 6518 6463 6547 6552
refl 6512
law 6554
subst 6515 6511 6463 6553 6555
+ 6351 1
+ 5974 128
= 6557 6558
+ 6484 5
+ 6560 1
= 6561 6485
all 6562
spec 23 5955 1260
spec 6563 112 6564
spec 6559 6086 6565
subst 6460 6512 6464 6556 6566
subst 6460 6464 6408 6510 6567
refl 6456
law 6569
subst 6459 6455 6408 6568 6570
+ 6352 1
+ 5973 6557
= 6572 6573
spec 6017 5956 6018
spec 6574 6086 6575
subst 6405 6456 6409 6571 6576
subst 6405 6409 6358 6454 6577
refl 6401
law 6579
subst 6404 6400 6358 6578 6580
+ 6353 1
+ 17 6572
= 6582 6583
spec 6029 5957 6030
spec 6584 6086 6585
subst 6355 6401 6359 6581 6586
subst 6355 6359 5961 6399 6587
+ 5958 4722
+ 6353 5941
= 6590 6582
= 5941 1
* 6079 1
* 6082 5
= 6594 1
* 6078 1
+ 55 6596
* 6081 5
+ 218 6598
= 6599 1
+ 1 6596
+ 5 6598
= 6602 8
= 6598 1
* 5951 1
+ 6605 6287
* 5970 5
* 419 5
+ 6607 6608
= 6609 1
+ 5952 6287
+ 5971 6608
= 6612 5992
* 419 1
= 6614 6300
spec 66 244 1260
spec 6615 1 6616
refl 6611
law 6618
subst 6613 6287 5953 6617 6619
+ 1 6608
= 6609 6621
= 6607 1
* 127 5953
* 244 5972
= 6625 1
* 1 127
* 6627 244
* 5955 1
* 5 6287
= 6629 6630
spec 86 1 1260
spec 85 127 6632
spec 6631 244 6633
* 127 1
* 6635 244
* 244 5
* 6637 419
= 6638 6300
= 6287 5953
spec 66 127 1260
spec 6640 1 6641
refl 6636
law 6643
subst 6639 6635 6627 6642 6644
= 1 6638
* 6637 1
* 244 59
= 6647 6648
* 6608 1
* 419 59
= 6650 6651
all 6652
spec 86 127 1260
spec 6653 1 6654
spec 6649 244 6655
subst 6646 6636 6624 6656 6644
subst 6626 6636 6628 6645 6657
subst 6626 6628 5952 6634 6658
* 127 6287
* 244 6608
= 6661 6287
refl 6660
law 6663
subst 6662 6287 5953 6617 6664
* 5970 1
* 244 6614
= 6666 6667
spec 6653 244 6654
spec 6668 1 6669
subst 6623 6660 6624 6665 6670
subst 6623 6624 5952 6659 6671
refl 6606
law 6673
subst 6622 6605 5952 6672 6674
subst 6610 6611 6085 6620 6675
* 6081 1
+ 6666 6614
= 6677 6678
* 6242 1
* 6011 1
+ 6681 59
= 6680 6682
all 6683
spec 80 5951 1260
spec 6684 244 6685
spec 6679 1 6686
subst 6604 6606 6085 6676 6687
refl 6601
law 6689
subst 6603 6596 6085 6688 6690
+ 1 6598
= 6599 6692
spec 56 1 1260
refl 6597
law 6695
subst 6693 55 1 6694 6696
subst 6600 6601 6086 6691 6697
* 6082 1
+ 55 6677
= 6699 6700
spec 6294 6078 6295
spec 6701 1 6702
subst 6595 6597 6086 6698 6703
= 5941 64
subst 6705 2622 6079 6334 5944
subst 6592 6593 6086 6704 6706
refl 6589
law 6708
subst 6591 4722 6086 6707 6709
+ 1 5941
= 5949 6711
= 5937 1
= 5937 4881
= 5936 1
= 5936 70
refl 5931
law 6717
subst 6716 2622 6079 6334 6718
subst 6715 6112 5965 6158 6719
refl 5932
law 6721
subst 6714 5931 5965 6720 6722
subst 6713 5995 5958 6033 6723
+ 5932 4722
refl 6725
law 6726
subst 6712 5932 5958 6724 6727
subst 5950 6589 6350 6710 6728
subst 5950 6350 5961 6588 6729
subst 5950 5961 5925 6349 6730
subst 5939 4722 17 5948 6731
subst 5930 5932 419 5935 6732
mp 5926 5927 6733
intro 6734
mp 5923 1260 6735
intro 6736
gen 6737
mp 5917 1260 6738
intro 6739
dne 6740
mp 5914 1260 6741
intro 6742
gen 6743
mp 249 5909 6744
intro 6745
dne 6746
mp 655 5903 6747
intro 6748
intro 6749
intro 6750
gen 6751
gen 6752
gen 6753
gen 6754
gen 6755
mp 665 5896 6756
intro 6757
+ 1019 17
* 838 6759
+ 112 6760
= 6761 1
* 5 112
* 1 6763
* 17 112
* 1 6765
* 112 112
* 17 6767
* 1 6768
+ 17 6765
+ 5 6770
+ 6769 6771
+ 6766 6772
+ 6764 6773
+ 64 6774
* 5 6759
+ 6776 112
* 6777 418
+ 6778 17
= 1 6779
= 6779 1
+ 6769 6770
+ 6766 6782
+ 6764 6783
+ 64 6784
+ 6785 5
* 5 17
* 17 127
* 5 6788
* 112 127
* 5 6790
* 127 127
* 112 6792
* 5 6793
+ 112 6790
+ 6794 6795
+ 6791 6796
+ 6789 6797
+ 6787 6798
+ 6799 17
= 6800 1
+ 6784 5
+ 64 6802
+ 6798 17
+ 6787 6804
+ 6787 1
= 6805 6806
= 6804 1
+ 6783 5
+ 6764 6809
+ 6797 17
+ 6789 6811
+ 6789 1
= 6812 6813
= 6811 1
+ 6782 5
+ 6766 6816
+ 6796 17
+ 6791 6818
+ 6791 1
= 6819 6820
= 6818 1
+ 6770 5
+ 6769 6823
+ 6795 17
+ 6794 6825
+ 6794 1
= 6826 6827
= 6825 1
+ 5 6765
+ 17 6830
+ 112 25
+ 17 113
= 6832 6833
all 6550
spec 34 17 1260
spec 6835 5 6836
spec 6834 6765 6837
+ 6765 5
+ 17 6839
+ 6790 17
+ 112 6841
= 6842 113
+ 6790 1
+ 1 6790
= 6844 6845
spec 15 6765 1260
spec 6846 5 6847
refl 6840
law 6849
subst 6843 6839 6830 6848 6850
+ 6795 1
+ 112 6844
= 6852 6853
+ 3564 1
= 6855 6548
all 6856
spec 23 17 1260
spec 6857 6765 6858
spec 6854 5 6859
subst 6829 6840 6831 6851 6860
subst 6829 6831 6771 6838 6861
refl 6824
law 6863
subst 6828 6823 6771 6862 6864
+ 6796 1
+ 6794 6852
= 6866 6867
* 244 244
* 127 6869
* 17 6870
+ 6871 5
+ 6872 1
+ 6871 8
= 6873 6874
all 6875
spec 23 6769 1260
spec 6876 6770 6877
spec 6868 5 6878
subst 6822 6824 6772 6865 6879
refl 6817
law 6881
subst 6821 6816 6772 6880 6882
+ 6797 1
+ 6791 6866
= 6884 6885
* 17 5951
+ 6887 5
+ 6888 1
+ 6887 8
= 6889 6890
all 6891
spec 23 6766 1260
spec 6892 6782 6893
spec 6886 5 6894
subst 6815 6817 6773 6883 6895
refl 6810
law 6897
subst 6814 6809 6773 6896 6898
+ 6798 1
+ 6789 6884
= 6900 6901
* 112 244
* 17 6903
+ 6904 5
+ 6905 1
+ 6904 8
= 6906 6907
all 6908
spec 23 6764 1260
spec 6909 6783 6910
spec 6902 5 6911
subst 6808 6810 6774 6899 6912
refl 6803
law 6914
subst 6807 6802 6774 6913 6915
+ 6799 1
+ 6787 6900
= 6917 6918
+ 6839 1
+ 6765 8
= 6920 6921
all 6922
spec 23 64 1260
spec 6923 6784 6924
spec 6919 5 6925
subst 6801 6803 6775 6916 6926
= 6779 42
= 6778 1
+ 6766 17
+ 64 6930
+ 51 112
* 6931 6932
+ 6791 112
+ 6787 6934
* 6935 6271
= 6936 1
+ 64 6764
+ 6938 6783
+ 6787 6789
+ 6940 1
+ 6787 6813
= 6941 6942
spec 6923 6764 6924
spec 6943 6783 6944
* 64 6932
* 6930 6932
+ 6946 6947
* 6787 6271
* 6934 6271
+ 6949 6950
= 6951 1
+ 6938 6947
+ 6940 6950
= 6954 6941
= 6950 1
+ 6766 6769
+ 6957 6770
+ 6791 6794
+ 6959 1
+ 6791 6827
= 6960 6961
spec 6892 6769 6893
spec 6962 6770 6963
* 6766 6932
* 17 6932
+ 6965 6966
* 6791 6271
* 112 6271
+ 6968 6969
= 6970 1
+ 6957 6966
+ 6959 6969
= 6973 6960
= 6969 1
+ 6125 6765
* 112 51
+ 6977 6790
= 6978 6845
spec 53 17 1260
refl 6976
law 6981
subst 6979 6125 17 6980 6982
* 112 353
+ 6977 485
= 6984 6985
* 127 8
* 127 5
+ 6988 6635
= 6987 6989
all 6990
spec 74 17 1260
spec 6991 51 6992
spec 6986 112 6993
subst 6975 6976 6770 6983 6994
refl 6972
law 6996
subst 6974 6966 6770 6995 6997
+ 1 6969
= 6970 6999
= 6968 1
* 6766 51
* 6766 112
+ 7002 7003
* 6791 51
* 6791 127
+ 7005 7006
= 7007 1
+ 6766 7003
+ 6791 7006
= 7010 6820
= 7006 1
* 6765 112
* 1 7013
* 6790 127
* 5 7015
= 7016 59
* 6790 1
* 112 6635
= 7018 7019
* 6988 1
* 127 59
= 7021 7022
all 7023
spec 86 17 1260
spec 7024 112 7025
spec 7020 112 7026
refl 7014
law 7028
subst 7017 7013 6768 7027 7029
* 6791 1
* 5 7018
= 7031 7032
spec 85 6765 6632
spec 7033 112 7034
subst 7012 7014 6769 7030 7035
refl 7009
law 7037
subst 7011 7003 6769 7036 7038
+ 1 7006
= 7007 7040
spec 53 6766 1260
refl 7004
law 7043
subst 7041 7002 6766 7042 7044
subst 7008 7009 6957 7039 7045
* 6791 353
+ 7005 7031
= 7047 7048
* 6887 8
* 6887 5
* 6887 1
+ 7051 7052
= 7050 7053
all 7054
spec 74 6766 1260
spec 7055 51 7056
spec 7049 112 7057
subst 7001 7004 6957 7046 7058
refl 6967
law 7060
subst 7000 6965 6957 7059 7061
subst 6971 6972 6958 6998 7062
* 6934 1
+ 7031 485
= 7064 7065
* 6888 1
+ 7052 59
= 7067 7068
all 7069
spec 80 6766 1260
spec 7070 17 7071
spec 7066 6932 7072
subst 6956 6967 6958 7063 7073
subst 6956 6958 6783 6964 7074
refl 6953
law 7076
subst 6955 6947 6783 7075 7077
+ 1 6950
= 6951 7079
= 6949 1
* 64 51
* 64 112
+ 7082 7083
* 6787 51
* 6787 127
+ 7085 7086
= 7087 1
+ 64 7083
+ 6787 7086
= 7090 6806
* 6787 1
* 5 70
= 7092 7093
spec 85 5 6632
spec 7094 112 7095
refl 7089
law 7097
subst 7091 7083 6764 7096 7098
+ 1 7086
= 7087 7100
spec 53 64 1260
refl 7084
law 7103
subst 7101 7082 64 7102 7104
subst 7088 7089 6938 7099 7105
* 6787 353
+ 7085 7092
= 7107 7108
* 6765 8
* 6765 5
* 6765 1
+ 7111 7112
= 7110 7113
all 7114
spec 74 64 1260
spec 7115 51 7116
spec 7109 112 7117
subst 7081 7084 6938 7106 7118
refl 6948
law 7120
subst 7080 6946 6938 7119 7121
subst 6952 6953 6939 7078 7122
* 6935 1
+ 7092 7064
= 7124 7125
* 6839 1
+ 7112 59
= 7127 7128
all 7129
spec 80 64 1260
spec 7130 6930 7131
spec 7126 6932 7132
subst 6937 6948 6939 7123 7133
subst 6937 6939 6785 6945 7134
* 6931 237
* 6935 418
= 7137 7124
= 418 1
+ 112 51
spec 6528 51 6529
= 1 6303
= 6303 1
+ 112 0
s 7144
= 6310 193
add0 112
law 7147
refl 7145
law 7149
subst 7146 7144 112 7148 7150
addS 112 0
law 7152
subst 7143 7145 237 7151 7153
refl 7140
law 7155
subst 7142 7140 237 7154 7156
subst 7139 7140 6932 7141 7157
refl 7136
law 7159
subst 7138 237 6932 7158 7160
* 1 418
= 6778 7162
= 6777 1
+ 64 6766
+ 7165 17
+ 6787 6791
+ 7167 1
+ 6787 6820
= 7168 7169
spec 6923 6766 6924
spec 7170 17 7171
= 6777 3754
= 6776 1
* 1 6830
* 5 25
+ 6787 59
= 7176 7177
spec 73 5 6176
spec 7178 6765 7179
= 6776 59
= 6759 1
= 6759 42
= 6635 6627
spec 66 112 1260
spec 7184 17 7185
refl 634
law 7187
subst 7183 541 6765 7186 7188
subst 7182 6839 6830 6848 7189
refl 637
law 7191
subst 7181 634 6830 7190 7192
subst 7174 7175 7165 7180 7193
refl 638
law 7195
subst 7173 637 7165 7194 7196
subst 7164 7166 6931 7172 7197
refl 639
law 7199
subst 7163 638 6931 7198 7200
subst 6929 7136 6933 7161 7201
subst 6929 6933 6785 7135 7202
refl 640
law 7204
subst 6928 639 6785 7203 7205
subst 6781 6786 6775 6927 7206
subst 6780 640 6775 7207 7205
+ 6769 6830
+ 6766 7209
+ 6764 7210
+ 64 7211
+ 17 7212
+ 17 6790
+ 6794 7214
+ 6791 7215
+ 6789 7216
+ 6787 7217
+ 112 7218
= 7219 1
+ 17 7211
+ 64 7221
+ 112 7217
+ 6787 7223
= 7224 6806
= 7223 1
+ 17 7210
+ 6764 7227
+ 112 7216
+ 6789 7229
= 7230 6813
= 7229 1
+ 17 7209
+ 6766 7233
+ 112 7215
+ 6791 7235
= 7236 6820
= 7235 1
+ 6769 6831
+ 112 7214
+ 6794 7240
= 7241 6827
refl 7239
law 7243
subst 7242 6831 6771 6838 7244
+ 112 6827
+ 6794 113
= 7246 7247
spec 6835 6769 6836
spec 7248 6830 7249
subst 7238 7239 6772 7245 7250
refl 7234
law 7252
subst 7237 7233 6772 7251 7253
+ 112 6820
+ 6791 113
= 7255 7256
spec 6835 6766 6836
spec 7257 7209 7258
subst 7232 7234 6773 7254 7259
refl 7228
law 7261
subst 7231 7227 6773 7260 7262
+ 112 6813
+ 6789 113
= 7264 7265
spec 6835 6764 6836
spec 7266 7210 7267
subst 7226 7228 6774 7263 7268
refl 7222
law 7270
subst 7225 7221 6774 7269 7271
+ 112 6806
+ 6787 113
= 7273 7274
spec 6835 64 6836
spec 7275 7211 7276
subst 7220 7222 6775 7272 7277
= 6761 113
= 6760 1
* 1 112
+ 1 7281
+ 51 7282
* 7283 6830
* 5 127
+ 5 7285
+ 51 7286
* 7287 7214
= 7288 1
+ 6764 6957
+ 64 7290
+ 6830 7291
+ 6789 6959
+ 6787 7293
+ 7214 7294
= 7295 1
+ 6769 6765
+ 6766 7297
+ 6764 7298
+ 64 7299
+ 5 7300
+ 6794 6790
+ 6791 7302
+ 6789 7303
+ 6787 7304
+ 17 7305
= 7306 1
+ 5 7299
+ 64 7308
+ 17 7304
+ 6787 7310
= 7311 6806
= 7310 1
+ 5 7298
+ 6764 7314
+ 17 7303
+ 6789 7316
= 7317 6813
= 7316 1
+ 5 7297
+ 6766 7320
+ 17 7302
+ 6791 7322
= 7323 6820
+ 17 6827
+ 6794 25
= 7325 7326
spec 6381 6769 6382
spec 7327 6765 7328
refl 7321
law 7330
subst 7324 7320 7209 7329 7331
+ 17 6820
+ 6791 25
= 7333 7334
spec 6381 6766 6382
spec 7335 7297 7336
subst 7319 7321 7210 7332 7337
refl 7315
law 7339
subst 7318 7314 7210 7338 7340
+ 17 6813
+ 6789 25
= 7342 7343
spec 6381 6764 6382
spec 7344 7298 7345
subst 7313 7315 7211 7341 7346
refl 7309
law 7348
subst 7312 7308 7211 7347 7349
+ 17 6806
+ 6787 25
= 7351 7352
spec 6381 64 6382
spec 7353 7299 7354
subst 7307 7309 7212 7350 7355
+ 6765 7291
+ 5 7357
+ 6790 7294
+ 17 7359
= 7360 25
= 7359 1
+ 6765 7290
+ 64 7363
+ 6790 7293
+ 6787 7365
= 7366 6806
= 7365 1
+ 6765 6957
+ 6764 7369
+ 6790 6959
+ 6789 7371
= 7372 6813
= 7371 1
+ 6765 6769
+ 6766 7375
+ 6790 6794
+ 6791 7377
= 7378 6820
spec 6846 6769 6847
refl 7376
law 7381
subst 7379 7375 7297 7380 7382
+ 6790 6820
+ 6791 6844
= 7384 7385
+ 5951 8
+ 5951 1
+ 5 7388
= 7387 7389
all 7390
spec 34 6765 1260
spec 7391 6766 7392
spec 7386 6769 7393
subst 7374 7376 7298 7383 7394
refl 7370
law 7396
subst 7373 7369 7298 7395 7397
+ 6790 6813
+ 6789 6844
= 7399 7400
spec 7391 6764 7392
spec 7401 6957 7402
subst 7368 7370 7299 7398 7403
refl 7364
law 7405
subst 7367 7363 7299 7404 7406
+ 6790 6806
+ 6787 6844
= 7408 7409
spec 7391 64 7392
spec 7410 7290 7411
subst 7362 7364 7300 7407 7412
refl 7358
law 7414
subst 7361 7357 7300 7413 7415
+ 7214 1
+ 17 6844
= 7417 7418
spec 6029 6765 6030
spec 7419 7291 7420
subst 7296 7358 7301 7416 7421
subst 7296 7301 7212 7356 7422
* 51 6830
* 7282 6830
+ 7424 7425
* 51 7214
* 7286 7214
+ 7427 7428
= 7429 1
+ 6830 7425
+ 7214 7428
= 7432 7417
= 7428 1
+ 6764 6769
+ 7165 7435
+ 6789 6794
+ 7167 7437
= 7438 1
+ 6766 7435
+ 64 7440
+ 6791 7437
+ 6787 7442
= 7443 6806
+ 6791 6813
+ 6789 6820
= 7445 7446
+ 6887 1
+ 5 7448
= 6890 7449
all 7450
spec 34 6766 1260
spec 7451 6764 7452
spec 7447 6769 7453
refl 7441
law 7455
subst 7444 7440 7290 7454 7456
spec 7170 7435 7171
subst 7439 7441 7291 7457 7458
* 7281 6830
+ 7175 7460
* 5 7214
* 7285 7214
+ 7462 7463
= 7464 1
+ 7165 7460
+ 7167 7463
= 7467 7168
= 7463 1
* 7281 5
* 7281 6765
+ 7470 7471
* 7285 17
* 7285 6790
+ 7473 7474
= 7475 1
+ 6764 7471
+ 6789 7474
= 7478 6813
= 7474 1
* 112 6765
* 1 7481
* 127 6790
* 5 7483
= 7484 59
= 7483 1
* 541 112
* 1019 127
= 7488 6627
refl 7487
law 7490
subst 7489 541 6765 7186 7491
= 1 7488
* 1019 1
* 127 485
= 7494 7495
all 6649
spec 86 112 1260
spec 7497 17 7498
spec 7496 112 7499
subst 7493 7487 7481 7500 7491
subst 7486 7487 7013 7492 7501
subst 7486 7013 6768 7027 7502
refl 7482
law 7504
subst 7485 7481 6768 7503 7505
* 7285 1
* 5 6635
= 7507 7508
spec 85 112 6632
spec 7509 6765 7510
subst 7480 7482 6769 7506 7511
refl 7477
law 7513
subst 7479 7471 6769 7512 7514
+ 1 7474
= 7475 7516
= 7473 1
* 1 148
* 5 146
= 7520 59
spec 7184 5 7185
refl 7519
law 7523
subst 7521 148 6763 7522 7524
spec 7509 5 7510
subst 7518 7519 6764 7525 7526
refl 7472
law 7528
subst 7517 7470 6764 7527 7529
subst 7476 7477 7435 7515 7530
* 7285 25
+ 7473 7507
= 7532 7533
* 17 244
* 7535 8
* 7535 5
* 7535 1
+ 7537 7538
= 7536 7539
all 7540
spec 74 7281 1260
spec 7541 5 7542
spec 7534 6765 7543
subst 7469 7472 7435 7531 7544
refl 7466
law 7546
subst 7468 7460 7435 7545 7547
+ 1 7463
= 7464 7549
refl 7461
law 7551
subst 7550 7175 7165 7180 7552
subst 7465 7466 7436 7548 7553
* 7286 1
+ 59 7507
= 7555 7556
spec 79 7281 6202
spec 7557 6830 7558
subst 7434 7461 7436 7554 7559
subst 7434 7436 7291 7459 7560
refl 7431
law 7562
subst 7433 7425 7291 7561 7563
+ 1 7428
= 7429 7565
= 7427 1
* 51 6765
+ 218 7568
* 51 6790
+ 2505 7570
= 7571 1
+ 5 7568
+ 17 7570
= 7574 25
spec 56 6765 1260
refl 7573
law 7577
subst 7575 7568 6765 7576 7578
+ 1 7570
= 7571 7580
spec 56 5 1260
refl 7569
law 7583
subst 7581 218 5 7582 7584
subst 7572 7573 6830 7579 7585
* 51 25
+ 2505 55
= 7587 7588
* 51 8
+ 218 55
= 7590 7591
all 7592
spec 74 51 1260
spec 7593 5 7594
spec 7589 6765 7595
subst 7567 7569 6830 7586 7596
refl 7426
law 7598
subst 7566 7424 6830 7597 7599
subst 7430 7431 7292 7564 7600
* 7287 1
+ 55 7555
= 7602 7603
spec 6294 7282 6295
spec 7604 6830 7605
subst 7289 7426 7292 7601 7606
subst 7289 7292 7212 7423 7607
* 7283 634
* 7287 6759
= 7610 7602
refl 7609
law 7612
subst 7611 634 6830 7190 7613
* 1 6759
= 6760 7615
= 838 1
+ 7282 51
+ 7286 51
= 7619 1
+ 51 7281
+ 1 7621
+ 5 353
+ 51 8
= 7623 7624
spec 34 1 1260
spec 33 51 7626
spec 7625 7281 7627
+ 7281 51
+ 1 7629
+ 7285 51
+ 5 7631
= 7632 8
+ 7285 1
+ 1 7285
= 7634 7635
spec 15 7281 1260
spec 7636 51 7637
refl 7630
law 7639
subst 7633 7629 7621 7638 7640
+ 7286 1
+ 5 7634
= 7642 7643
spec 22 7281 6072
spec 7644 51 7645
subst 7620 7630 7622 7641 7646
subst 7620 7622 7283 7628 7647
s 7282
= 1 7619
+ 7282 0
s 7651
+ 7286 0
s 7653
= 7654 193
add0 7282
law 7656
refl 7652
law 7658
subst 7655 7651 7282 7657 7659
addS 7282 0
law 7661
subst 7620 7652 7649 7660 7662
refl 7618
law 7664
subst 7650 7618 7649 7663 7665
= 838 193
= 740 1
* 6932 1
* 6271 5
= 7670 1
+ 55 485
+ 218 6988
= 7673 1
+ 1 485
+ 5 6988
= 7676 8
spec 7184 1 7185
refl 7675
law 7679
subst 7677 485 7281 7678 7680
+ 1 6988
= 7673 7682
refl 7672
law 7684
subst 7683 55 1 6694 7685
subst 7674 7675 7282 7681 7686
* 6271 1
+ 55 6635
= 7688 7689
spec 6294 112 6295
spec 7690 1 7691
subst 7671 7672 7282 7687 7692
= 740 64
refl 363
law 7695
subst 7694 237 6932 7158 7696
subst 7668 7669 7282 7693 7697
refl 633
law 7699
subst 7667 363 7282 7698 7700
subst 7617 7649 7618 7666 7701
subst 7617 7618 7283 7648 7702
refl 635
law 7704
subst 7616 633 7283 7703 7705
subst 7280 7609 7284 7614 7706
subst 7280 7284 7212 7608 7707
refl 636
law 7709
subst 7279 635 7212 7708 7710
subst 6762 7213 6775 7278 7711
subst 6762 6775 640 7208 7712
gen 7713
gen 7714
gen 7715
gen 7716
mp 645 6758 7717
intro 7718
imp 614 5488
all 7720
imp 7721 89
all 7722
imp 7723 89
imp 204 7724
all 7725
spec 7725 1 1260
spec 92 1 1260
mp 92 7727 7728
intro 7729
imp 362 5488
all 7731
imp 7732 89
all 7733
imp 7734 89
imp 571 7735
imp 7725 7736
all 7737
imp 236 623
all 7739
imp 7740 89
all 7741
imp 7742 89
imp 97 7743
ind 7725
* 6 112
s 7746
* 7747 1
* 378 0
s 7749
= 7748 7750
imp 7751 89
all 7752
imp 7753 89
imp 236 7754
all 7755
spec 7741 0 1260
spec 181 1 1260
imp 97 186
imp 4007 7759
= 837 17
imp 7761 89
all 7762
imp 7763 89
imp 108 4040
imp 7764 7765
all 7766
spec 125 193 1260
spec 7767 0 7768
spec 7760 1 7769
mp 236 7770 1260
spec 97 1 1260
mp 97 7771 7772
mp 180 7758 7773
intro 7774
dne 7775
intro 7776
gen 7777
mp 7756 7757 7778
intro 7779
intro 7780
mp 7744 7745 7781
spec 4685 5 4686
mp 102 7783 4688
mp 571 7784 1260
mp 204 1260 7785
= 7 418
imp 7787 89
all 7788
imp 7789 89
* 437 17
s 7791
= 5498 7792
imp 7793 89
all 7794
imp 7795 89
imp 7790 7796
all 7797
imp 7798 89
all 7799
imp 7800 89
* 576 5
= 7802 5709
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
= 169 112
imp 7809 89
all 7810
imp 7811 89
= 113 112
imp 7813 89
all 7814
imp 7815 89
* 689 5
= 7817 5720
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
imp 5479 7824
imp 5648 7825
imp 4142 7826
imp 4135 7827
imp 3638 4184
imp 476 7829
all 7830
* 857 5
s 5745
= 7832 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 571 7840
imp 4265 7841
imp 7831 7842
imp 4180 7843
all 7844
= 353 426
imp 7846 89
all 7847
imp 7848 89
= 59 272
imp 7850 89
all 7851
imp 7852 89
imp 556 7853
imp 476 7854
all 7855
* 2827 5
* 4338 1
s 7858
= 7857 7859
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 571 7866
imp 567 7867
imp 7856 7868
imp 7849 7869
all 7870
all 7871
spec 592 112 1260
spec 7872 17 7873
spec 7845 17 7874
spec 7828 5 7875
mp 552 7876 1260
mp 563 7877 1260
spec 92 17 1260
mp 7816 7878 7879
mp 7812 7880 1260
* 994 17
s 7882
= 5864 7883
imp 7884 89
all 7885
imp 7886 89
imp 1157 7887
all 7888
imp 7889 89
all 7890
imp 7891 89
* 4439 1
* 1415 17
s 7894
= 7893 7895
imp 7896 89
all 7897
imp 7898 89
imp 1041 7899
all 7900
imp 7901 89
all 7902
imp 7903 89
* 127 7883
+ 7905 17
* 994 7906
s 7907
= 5864 7908
imp 7909 89
all 7910
imp 7911 89
imp 1157 7912
all 7913
* 17 5709
+ 7915 1
spec 7902 7916 1260
* 2827 1
= 7918 5
imp 7919 89
all 7920
imp 7921 89
s 5941
* 5546 7923
* 112 7923
+ 7925 5
* 437 7926
s 7927
= 1 7908
* 994 1
s 7930
* 127 7931
+ 7932 1
* 994 7933
s 7934
* 5838 7931
= 7935 7936
* 1415 1
s 7938
* 5 7939
+ 7940 1
* 1415 7941
s 7942
* 1415 5
s 7944
* 7945 7939
= 7943 7946
all 7947
spec 602 437 1260
spec 7948 112 7949
spec 7937 5 7950
refl 7928
law 7952
subst 7929 7928 7924 7951 7953
= 1 127
imp 7955 89
* 5838 7883
= 5864 7957
imp 7958 89
all 7959
imp 7960 89
* 1415 244
s 7962
= 7918 7963
imp 7964 89
all 7965
imp 7966 89
* 7963 5
= 7918 7968
imp 7969 89
all 7970
imp 7971 89
imp 7967 7972
= 5790 17
imp 7974 89
all 7975
imp 7976 89
= 5790 69
imp 7978 89
all 7979
imp 7980 89
imp 7977 7981
all 7982
* 193 419
s 7984
spec 496 7985 1260
spec 7983 5546 7986
spec 7973 7923 7987
= 7893 7963
imp 7989 89
all 7990
imp 7991 89
imp 906 7992
spec 7993 1 1260
spec 209 127 2967
spec 498 127 2969
mp 1157 7996 1260
mp 3467 7995 7997
mp 7956 7998 1260
mp 1067 7994 7999
mp 5868 7988 8000
mp 7961 1260 8001
intro 8002
* 1415 112
s 8004
* 7963 8005
= 7893 8006
imp 8007 89
all 8008
imp 8009 89
subst 3017 1 127 1260 3019
* 1646 1
= 8012 5
imp 8013 89
all 8014
imp 8015 89
* 7923 5546
= 1 7957
* 5838 1
* 1 5838
= 8019 8020
spec 66 5546 1260
spec 8021 7923 8022
refl 7924
law 8024
subst 8018 7924 8017 8023 8025
* 978 1
= 8027 7883
imp 8028 89
all 8029
imp 8030 89
= 8012 8005
imp 8032 89
all 8033
imp 8034 89
* 8005 5
= 8012 8036
imp 8037 89
all 8038
imp 8039 89
imp 8035 8040
* 1784 1
= 8042 17
imp 8043 89
all 8044
imp 8045 89
= 8042 69
imp 8047 89
all 8048
imp 8049 89
imp 8046 8050
all 8051
spec 496 421 1260
spec 8052 7923 8053
spec 8041 5546 8054
* 421 17
= 8056 7923
spec 8029 17 1260
mp 8057 8058 1260
intro 8059
mp 8031 8055 8060
subst 8016 8017 7924 8026 8061
subst 8010 127 1 8011 8062
mp 7961 1260 8063
intro 8064
mp 7956 8003 8065
intro 8066
dne 8067
subst 7922 7924 7928 7954 8068
intro 8069
gen 8070
mp 7914 7917 8071
intro 8072
mp 7904 1260 8073
intro 8074
gen 8075
mp 7805 1260 8076
intro 8077
dne 8078
mp 7892 1260 8079
intro 8080
gen 8081
mp 7808 7881 8082
intro 8083
dne 8084
mp 7801 1260 8085
intro 8086
gen 8087
mp 7723 7786 8088
intro 8089
dne 8090
intro 8091
intro 8092
gen 8093
mp 7738 7782 8094
mp 7726 7730 8095
intro 8096
intro 8097
gen 8098
gen 8099
mp 632 7719 8100
intro 8101
* 17 2760
+ 8103 5
* 112 8104
s 8105
= 8106 1
* 17 17
* 5 8108
* 1 8109
* 1 17
+ 8111 6787
+ 8110 8112
+ 51 8113
s 541
* 8115 2760
= 1 8116
= 8116 1
+ 51 6787
+ 51 8111
* 8119 8120
+ 51 6765
+ 51 6763
* 8122 8123
= 8124 1
+ 8110 6787
+ 8120 8126
* 5 6768
+ 8128 6765
+ 8123 8129
= 8130 1
+ 8111 8126
+ 51 8132
+ 6763 8129
+ 51 8134
= 8135 353
+ 8128 1
+ 6763 8137
+ 6763 1
+ 8128 8139
= 8138 8140
+ 6788 8
+ 6788 1
+ 5 8143
= 8142 8144
all 8145
spec 34 8111 1260
spec 8146 8110 8147
spec 8141 6787 8148
refl 8133
law 8150
subst 8136 8132 8113 8149 8151
+ 8123 1
+ 51 8139
= 8153 8154
+ 6290 1
= 8156 7624
all 8157
spec 23 51 1260
spec 8158 8111 8159
spec 8155 8126 8160
subst 8131 8133 8114 8152 8161
* 51 8120
* 6787 8120
+ 8163 8164
* 51 8123
* 6765 8123
+ 8166 8167
= 8168 1
+ 8120 8164
+ 8123 8167
= 8171 8153
= 8167 1
+ 6787 8110
+ 6765 1
+ 1 6765
= 8175 8176
spec 15 6787 1260
spec 8177 8110 8178
* 6787 8111
+ 7085 8180
* 6765 51
* 6765 6763
+ 8182 8183
= 8184 1
+ 6787 8180
+ 6765 8183
= 8187 8175
= 8183 1
* 1 8108
* 5 8190
* 5 6767
* 17 8192
= 8193 1
* 64 8108
spec 7094 8108 7095
* 59 8108
* 69 6767
* 1 6767
= 8198 8199
= 70 8111
spec 66 5 1260
spec 8201 1 8202
refl 8197
law 8204
subst 8200 59 64 8203 8205
= 1 8198
* 148 1
* 112 59
= 8208 8209
all 8210
spec 86 5 1260
spec 8211 1 8212
spec 84 8108 8213
subst 8207 8197 8191 8214 8205
subst 8194 8197 8195 8206 8215
subst 8194 8195 8110 8196 8216
* 17 8111
* 5 8218
* 112 6763
* 17 8220
= 8221 70
= 8220 1
* 8111 17
* 6763 1
* 5 485
= 8225 8226
spec 85 17 6632
spec 8227 17 8228
* 70 17
* 148 112
= 8231 7281
= 485 7281
spec 66 17 1260
spec 8233 1 8234
refl 8230
law 8236
subst 8232 70 8111 8235 8237
= 1 8231
spec 7024 1 7025
spec 8210 17 8240
subst 8239 8230 8218 8241 8237
subst 8223 8230 8224 8238 8242
subst 8223 8224 8190 8229 8243
refl 8219
law 8245
subst 8222 8218 8190 8244 8246
* 17 485
= 7112 8248
spec 8211 17 8212
spec 8249 8111 8250
subst 8189 8219 8191 8247 8251
subst 8189 8191 8110 8217 8252
refl 8186
law 8254
subst 8188 8180 8110 8253 8255
+ 1 8183
= 8184 8257
spec 53 6787 1260
refl 8181
law 8260
subst 8258 7085 6787 8259 8261
subst 8185 8186 8174 8256 8262
* 6765 353
+ 8182 7112
= 8264 8265
* 6790 8
* 6790 5
+ 8268 7018
= 8267 8269
all 8270
spec 74 6787 1260
spec 8271 51 8272
spec 8266 8111 8273
subst 8173 8181 8174 8263 8274
subst 8173 8174 8126 8179 8275
refl 8170
law 8277
subst 8172 8164 8126 8276 8278
+ 1 8167
= 8168 8280
= 8166 1
* 51 51
* 51 8111
+ 8283 8284
* 51 6763
+ 8283 8286
= 8287 1
+ 51 8284
+ 51 8286
= 8290 353
spec 56 8111 1260
refl 8289
law 8293
subst 8291 8284 8111 8292 8294
+ 1 8286
= 8287 8296
spec 56 51 1260
refl 8285
law 8299
subst 8297 8283 51 8298 8300
subst 8288 8289 8120 8295 8301
* 51 353
+ 8283 55
= 8303 8304
spec 7593 51 7594
spec 8305 8111 8306
subst 8282 8285 8120 8302 8307
refl 8165
law 8309
subst 8281 8163 8120 8308 8310
subst 8169 8170 8127 8279 8311
* 8122 1
+ 55 7112
= 8313 8314
spec 6294 6787 6295
spec 8315 8120 8316
subst 8125 8165 8127 8312 8317
subst 8125 8127 8114 8162 8318
* 8119 594
* 8122 2760
= 8321 8313
= 2760 1
+ 8111 51
+ 1 6763
= 8139 8325
spec 15 8111 1260
spec 8326 51 8327
s 8111
+ 6763 51
= 1 8330
= 8330 1
+ 8111 0
s 8333
+ 6763 0
s 8335
= 8336 193
add0 8111
law 8338
refl 8334
law 8340
subst 8337 8333 8111 8339 8341
addS 8111 0
law 8343
subst 8332 8334 8329 8342 8344
refl 8324
law 8346
subst 8331 8324 8329 8345 8347
= 2760 193
refl 594
law 8350
subst 8349 70 8111 8235 8351
subst 8323 8329 8324 8348 8352
subst 8323 8324 8120 8328 8353
refl 8320
law 8355
subst 8322 594 8120 8354 8356
* 1 2760
= 8116 8358
= 8115 1
+ 6787 51
spec 8177 51 8178
s 6787
+ 6765 51
= 1 8364
= 8364 1
+ 6787 0
s 8367
+ 6765 0
s 8369
= 8370 193
add0 6787
law 8372
refl 8368
law 8374
subst 8371 8367 6787 8373 8375
addS 6787 0
law 8377
subst 8366 8368 8363 8376 8378
refl 8361
law 8380
subst 8365 8361 8363 8379 8381
= 8115 193
spec 8233 5 8234
refl 306
law 8385
subst 8383 69 6787 8384 8386
subst 8360 8363 8361 8382 8387
subst 8360 8361 8119 8362 8388
refl 599
law 8390
subst 8359 306 8119 8389 8391
subst 8118 8320 8121 8357 8392
subst 8118 8121 8114 8319 8393
subst 8117 599 8114 8394 8391
+ 8113 51
+ 6763 6765
+ 8128 8397
+ 8398 51
= 8399 1
+ 51 8112
+ 8110 8401
+ 8128 353
+ 51 8137
= 8403 8404
* 17 6793
+ 8406 8
+ 8406 1
+ 5 8408
= 8407 8409
all 8410
spec 34 8110 1260
spec 8411 51 8412
spec 8405 8112 8413
+ 8112 51
+ 8110 8415
+ 8397 51
+ 8128 8417
= 8418 8137
= 8417 1
+ 8111 8119
+ 6763 353
= 8422 8154
spec 8146 51 8147
spec 8423 6787 8424
+ 8111 8361
+ 6763 8364
= 8427 8139
refl 8426
law 8429
subst 8428 8361 8119 8362 8430
+ 8397 1
+ 6763 8175
= 8432 8433
+ 6788 5
+ 8435 1
= 8436 8142
all 8437
spec 23 8111 1260
spec 8438 6787 8439
spec 8434 51 8440
subst 8420 8426 8421 8431 8441
subst 8420 8421 8401 8425 8442
refl 8416
law 8444
subst 8419 8415 8401 8443 8445
+ 8398 1
+ 8128 8432
= 8447 8448
+ 8406 5
+ 8450 1
= 8451 8407
all 8452
spec 23 8110 1260
spec 8453 8112 8454
spec 8449 51 8455
subst 8400 8416 8402 8446 8456
subst 8400 8402 8114 8414 8457
s 8113
= 1 8399
+ 8113 0
s 8461
+ 8398 0
s 8463
= 8464 193
add0 8113
law 8466
refl 8462
law 8468
subst 8465 8461 8113 8467 8469
addS 8113 0
law 8471
subst 8400 8462 8459 8470 8472
refl 8396
law 8474
subst 8460 8396 8459 8473 8475
= 8106 193
= 8105 1
* 1 6787
+ 8479 5
+ 1 8480
* 17 8481
* 5 6765
+ 8483 17
+ 5 8484
* 112 8485
= 8486 1
* 17 8480
+ 70 8488
* 112 8484
+ 148 8490
= 8491 1
+ 8111 8488
+ 6763 8490
= 8494 8139
= 8490 1
* 17 8479
+ 8497 69
* 112 8483
+ 8499 541
= 8500 1
+ 8110 69
+ 8128 541
= 8503 8137
refl 8502
law 8505
subst 8504 69 6787 8384 8506
+ 1 541
= 8500 8508
= 8499 1
* 17 6787
* 1 8511
* 5 7481
= 8513 59
= 7481 1
* 6787 17
spec 8249 17 8250
* 69 17
= 7487 7281
refl 8518
law 8520
subst 8519 69 6787 8384 8521
= 1 7487
* 541 1
* 112 70
= 8524 8525
spec 7024 5 7025
spec 8526 17 8527
subst 8523 8518 8511 8528 8521
subst 8515 8518 8516 8522 8529
subst 8515 8516 8109 8517 8530
refl 8512
law 8532
subst 8514 8511 8109 8531 8533
* 8111 6787
spec 8227 6787 8228
* 70 6787
* 148 6765
= 8538 6766
refl 8537
law 8540
subst 8539 70 8111 8235 8541
= 1 8538
spec 8210 6787 8240
subst 8543 8537 8497 8544 8541
subst 8510 8537 8535 8542 8545
subst 8510 8535 8512 8536 8546
subst 8510 8512 8110 8534 8547
refl 8498
law 8549
subst 8509 8497 8110 8548 8550
subst 8501 8502 8126 8507 8551
+ 8483 1
* 112 8553
+ 8499 485
= 8554 8555
spec 6991 8479 6992
spec 8556 5 8557
subst 8496 8498 8126 8552 8558
refl 8493
law 8560
subst 8495 8488 8126 8559 8561
+ 1 8490
= 8491 8563
refl 8489
law 8565
subst 8564 70 8111 8235 8566
subst 8492 8493 8132 8562 8567
spec 6991 1 6992
spec 6138 8480 8569
subst 8487 8489 8132 8568 8570
subst 8487 8132 8113 8149 8571
= 8105 485
= 8104 1
+ 8480 1
+ 8484 5
= 8576 1
+ 8479 13
+ 8483 8
+ 5 8553
= 8579 8580
* 17 6790
+ 8582 8
+ 8582 1
+ 5 8584
= 8583 8585
all 8586
spec 34 8479 1260
spec 8587 1 8588
spec 8581 5 8589
+ 8479 8
+ 8483 18
= 8592 8553
refl 8591
law 8594
subst 8593 8 13 6339 8595
+ 8484 1
+ 8483 25
= 8597 8598
+ 8582 5
+ 8600 1
= 8601 8583
all 8602
spec 23 8479 1260
spec 8603 5 8604
spec 8599 1 8605
subst 8577 8591 8578 8596 8606
subst 8577 8578 8481 8590 8607
= 8104 13
= 8103 1
* 5 8120
* 17 8123
= 8612 1
+ 5 8479
spec 5457 8479 5458
* 5 8111
+ 6122 8616
* 17 6763
+ 6125 8618
= 8619 1
+ 5 8616
+ 17 8618
= 8622 25
= 8618 1
* 64 17
spec 7094 17 7095
* 59 17
* 69 112
= 8628 7281
refl 8627
law 8630
subst 8629 59 64 8203 8631
= 1 8628
spec 84 17 8213
subst 8633 8627 8616 8634 8631
subst 8624 8627 8625 8632 8635
subst 8624 8625 8479 8626 8636
refl 8621
law 8638
subst 8623 8616 8479 8637 8639
+ 1 8618
= 8619 8641
refl 8617
law 8643
subst 8642 6122 5 6148 8644
subst 8620 8621 8614 8640 8645
spec 6155 8111 6156
subst 8613 8617 8614 8646 8647
subst 8613 8614 8480 8615 8648
= 8103 70
refl 595
law 8651
subst 8650 594 8120 8354 8652
subst 8610 8611 8480 8649 8653
refl 596
law 8655
subst 8609 595 8480 8654 8656
subst 8574 8575 8481 8608 8657
refl 597
law 8659
subst 8573 596 8481 8658 8660
subst 8478 8482 8113 8572 8661
refl 598
law 8663
subst 8477 597 8113 8662 8664
subst 8107 8459 8396 8476 8665
subst 8107 8396 8114 8458 8666
subst 8107 8114 599 8395 8667
gen 8668
gen 8669
gen 8670
mp 603 8102 8671
intro 8672
* 2532 5
* 421 1
s 8675
= 8674 8676
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
= 58 244
imp 8684 89
all 8685
spec 4141 193 1260
spec 357 1 1260
mp 357 8687 8688
= 113 127
imp 8690 89
all 8691
imp 8692 89
imp 807 186
imp 3969 8694
spec 7767 17 7768
spec 8695 112 8696
+ 193 5
= 8698 17
spec 612 5 1260
+ 6 17
= 8701 1
+ 51 13
+ 168 5
= 1 8704
= 8704 1
+ 51 17
+ 8707 5
= 8708 1
+ 51 18
= 8710 353
refl 7624
law 8712
subst 8711 8 13 6339 8713
+ 8707 1
+ 51 25
= 8715 8716
spec 8158 5 8159
spec 8717 1 8718
subst 8709 7624 8703 8714 8719
= 8704 13
= 168 1
+ 5 51
spec 5457 51 5458
+ 17 51
= 1 8725
= 8725 1
+ 5 0
s 8728
+ 17 0
s 8730
= 8731 193
add0 5
law 8733
refl 8729
law 8735
subst 8732 8728 5 8734 8736
addS 5 0
law 8738
subst 8727 8729 6 8737 8739
refl 8723
law 8741
subst 8726 8723 6 8740 8742
subst 8722 8723 6290 8724 8743
refl 7
law 8745
subst 8721 6 6290 8744 8746
subst 8706 8156 8703 8720 8747
subst 8705 7 8703 8748 8746
+ 353 5
spec 8158 1 8159
spec 8157 5 8751
= 8701 42
= 6 1
+ 1 51
spec 15 1 1260
spec 14 51 8756
= 1 8723
= 8723 1
+ 1 0
s 8760
= 8729 193
add0 1
law 8763
refl 8761
law 8765
subst 8762 8760 1 8764 8766
addS 1 0
law 8768
subst 8759 8761 193 8767 8769
refl 8755
law 8771
subst 8758 8755 193 8770 8772
subst 8754 8755 353 8757 8773
refl 8698
law 8775
subst 8753 193 353 8774 8776
subst 8702 8750 8703 8752 8777
subst 8702 8703 7 8749 8778
subst 8702 7 17 1260 8779
mp 8699 8700 8780
intro 8781
mp 614 8697 8782
mp 8693 8783 1260
mp 5479 8689 8784
* 2794 5
s 8027
= 8786 8787
imp 8788 89
all 8789
imp 8790 89
imp 8791 89
all 8792
imp 8793 89
* 2532 1
* 2531 2531
* 2531 8796
s 8797
= 8795 8798
imp 8799 89
all 8800
= 353 2531
imp 8802 89
all 8803
imp 8804 89
spec 539 572 1260
= 353 740
imp 8807 89
all 8808
imp 8809 89
imp 476 8810
imp 5656 8811
spec 483 168 1260
spec 8812 244 8813
mp 5652 8814 5687
mp 4180 8815 1260
mp 8805 8806 8816
* 254 272
s 8818
* 8819 5
s 8012
= 8820 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
* 418 17
* 418 2793
* 8829 8830
+ 8831 5
* 2794 8832
= 8833 8787
imp 8834 89
all 8835
imp 8836 89
* 237 5
* 237 2531
* 8838 8839
+ 8840 1
spec 8826 8841 1260
* 2532 8841
* 421 8840
s 8844
= 8843 8845
spec 8835 8840 1260
= 8833 1
* 2532 8840
+ 8849 8795
* 2794 8831
+ 8851 8786
= 8852 1
+ 8849 8798
* 2793 2793
* 2793 8855
s 8856
+ 8851 8857
= 8858 1
* 688 8840
s 8860
+ 8849 8861
* 2576 8831
s 8863
+ 8851 8864
= 8865 1
+ 2532 688
* 8867 8840
s 8868
+ 2794 2576
* 8870 8831
s 8871
* 1 8831
s 8873
= 8872 8874
= 1 978
= 978 1
+ 237 168
* 8878 419
s 8879
+ 418 237
* 8881 426
s 8882
= 8883 1
+ 2531 688
s 8885
= 1 8870
+ 2794 1
+ 2793 1
s 8889
= 8888 8890
spec 11 2531 1260
spec 8891 688 8892
refl 8867
law 8894
subst 8887 8867 8886 8893 8895
= 8883 193
* 8881 1
+ 743 363
= 8898 8899
+ 254 5
* 8901 1
+ 4897 59
= 8902 8903
all 8904
spec 80 237 1260
spec 8905 168 8906
spec 8900 419 8907
refl 8880
law 8909
subst 8897 8879 8885 8908 8910
subst 8884 8886 8867 8896 8911
* 1 426
s 8913
= 978 8914
+ 237 17
s 8916
= 1 8881
addS 237 17
law 8919
refl 8878
law 8921
subst 8918 8878 8917 8920 8922
= 254 193
+ 418 112
= 1 8925
refl 8916
law 8927
subst 8926 8916 127 1260 8928
refl 418
law 8930
subst 8924 127 8916 8929 8931
subst 6302 8917 8878 8923 8932
refl 421
law 8934
subst 8915 418 8878 8933 8935
subst 8877 8880 8867 8912 8936
subst 8876 421 8867 8937 8935
refl 8869
law 8939
subst 8875 8867 421 8938 8940
+ 8849 8860
s 8942
+ 8851 8863
s 8944
= 8945 193
= 1 8871
* 8870 1
* 2794 1
* 2576 1
+ 8949 8950
= 8948 8951
+ 8819 5
* 8953 1
* 8819 1
+ 8955 59
= 8954 8956
all 8957
spec 80 2532 1260
spec 8958 688 8959
spec 8952 8840 8960
refl 8868
law 8962
subst 8947 8868 8942 8961 8963
refl 8943
law 8965
subst 8946 8942 8868 8964 8966
addS 8849 8860
law 8968
subst 8866 8943 8869 8967 8969
subst 8866 8869 8845 8941 8970
+ 8851 193
= 8858 8972
= 1 8863
= 8863 1
* 168 8838
* 419 8839
* 8976 8977
* 426 8830
* 1 8979
= 8980 8856
* 237 8829
= 1 8982
= 8982 1
* 168 5
* 237 8985
* 237 17
* 418 8987
= 8988 743
refl 8986
law 8990
subst 8989 8985 419 1260 8991
+ 8483 6763
+ 6787 8993
+ 5 8994
= 1 8988
= 8988 1
+ 5 6787
* 6932 8998
* 6271 6770
= 9000 1
+ 8998 8993
+ 6770 1
+ 17 8175
= 9003 9004
spec 6029 6787 6030
spec 9005 8993 9006
* 51 8998
* 112 8998
+ 9008 9009
* 51 6770
* 127 6770
+ 9011 9012
= 9013 1
+ 8998 9009
+ 6770 9012
= 9016 9003
= 9012 1
+ 6763 8483
+ 1 6788
= 8143 9020
spec 15 6763 1260
spec 9021 8483 9022
* 112 6787
+ 148 9024
* 127 6765
+ 146 9026
= 9027 1
+ 6763 9024
+ 6788 9026
= 9030 8143
= 9026 1
* 5 541
* 17 1019
= 9034 70
refl 9033
law 9036
subst 9035 541 6765 7186 9037
* 6763 17
* 6788 1
* 17 6635
= 9040 9041
spec 8211 112 8212
spec 9042 17 9043
* 148 17
* 146 112
= 9046 7281
refl 9045
law 9048
subst 9047 148 6763 7522 9049
= 1 9046
* 146 1
* 127 70
= 9052 9053
spec 7497 5 7498
spec 9054 17 9055
subst 9051 9045 9024 9056 9049
subst 9032 9045 9039 9050 9057
subst 9032 9039 9033 9044 9058
subst 9032 9033 8483 9038 9059
refl 9029
law 9061
subst 9031 9024 8483 9060 9062
+ 1 9026
= 9027 9064
refl 9025
law 9066
subst 9065 148 6763 7522 9067
subst 9028 9029 9019 9063 9068
* 127 25
+ 146 6635
= 9070 9071
* 244 8
+ 6637 6287
= 9073 9074
all 9075
spec 74 112 1260
spec 9076 5 9077
spec 9072 6787 9078
subst 9018 9025 9019 9069 9079
subst 9018 9019 8993 9023 9080
refl 9015
law 9082
subst 9017 9009 8993 9081 9083
+ 1 9012
= 9013 9085
= 9011 1
* 51 6787
+ 218 9088
+ 2505 7568
= 9090 1
+ 5 9088
+ 17 7568
= 9093 25
spec 56 6787 1260
refl 9092
law 9096
subst 9094 9088 6787 9095 9097
+ 1 7568
= 9090 9099
refl 9089
law 9101
subst 9100 218 5 7582 9102
subst 9091 9092 8998 9098 9103
spec 7589 6787 7595
subst 9087 9089 8998 9104 9105
refl 9010
law 9107
subst 9086 9008 8998 9106 9108
subst 9014 9015 9002 9084 9109
spec 7690 8998 7691
subst 9001 9010 9002 9110 9111
subst 9001 9002 8995 9007 9112
* 6932 8985
* 6271 8987
= 9115 7688
= 8987 1
* 8707 5
* 6932 17
= 9119 1
+ 218 69
+ 2505 541
= 9122 1
+ 5 69
+ 17 541
= 9125 25
refl 9124
law 9127
subst 9126 69 6787 8384 9128
= 9122 8508
refl 9121
law 9131
subst 9130 218 5 7582 9132
subst 9123 9124 8998 9129 9133
= 7669 7672
spec 6294 17 6295
spec 9135 5 9136
subst 9120 9121 8998 9134 9137
= 8987 8111
= 237 1
spec 3755 51 3756
= 1 7140
= 7140 1
= 7145 193
add0 17
law 9145
refl 8731
law 9147
subst 9144 8730 17 9146 9148
addS 17 0
law 9150
subst 9143 8731 168 9149 9151
refl 8725
law 9153
subst 9142 8725 168 9152 9154
subst 9140 8725 8707 9141 9155
refl 8985
law 9157
subst 9139 168 8707 9156 9158
subst 9117 9118 8998 9138 9159
refl 9114
law 9161
subst 9116 8985 8998 9160 9162
* 1 8987
= 8988 9164
subst 9165 237 6932 7158 8991
subst 8997 9114 8999 9163 9166
subst 8997 8999 8995 9113 9167
subst 8996 8986 8995 9168 8991
+ 5 6763
* 8707 9170
+ 17 6788
* 6932 9172
= 9173 1
+ 6787 8483
+ 9170 9175
+ 6765 8582
+ 9172 9177
= 9178 1
+ 6763 9175
+ 5 9180
+ 6788 9177
+ 17 9182
= 9183 25
= 9182 1
+ 6787 9019
+ 6788 8582
+ 6765 9187
= 9188 8175
refl 9186
law 9190
subst 9189 9019 8993 9023 9191
+ 6788 8175
+ 6765 8143
= 9193 9194
+ 6903 8
+ 6903 1
+ 5 9197
= 9196 9198
all 9199
spec 34 6763 1260
spec 9200 6787 9201
spec 9195 8483 9202
subst 9185 9186 8994 9192 9203
refl 9181
law 9205
subst 9184 9180 8994 9204 9206
+ 9172 1
+ 17 8143
= 9208 9209
spec 6029 6763 6030
spec 9210 9175 9211
subst 9179 9181 8995 9207 9212
* 51 9170
* 17 9170
+ 9214 9215
* 51 9172
* 112 9172
+ 9217 9218
= 9219 1
+ 9170 9215
+ 9172 9218
= 9222 9208
= 9218 1
+ 69 8618
* 112 6788
+ 541 9226
= 9227 1
+ 6787 8618
+ 6765 9226
= 9230 8175
= 9226 1
* 6787 112
spec 8249 112 8250
* 541 127
= 9235 6627
refl 8628
law 9237
subst 9236 69 6787 8384 9238
= 1 9235
spec 8526 112 8527
subst 9240 8628 8618 9241 9238
subst 9232 8628 9233 9239 9242
subst 9232 9233 8483 9234 9243
refl 9229
law 9245
subst 9231 8618 8483 9244 9246
+ 1 9226
= 9227 9248
refl 9225
law 9250
subst 9249 69 6787 8384 9251
subst 9228 9229 9175 9247 9252
* 112 25
+ 541 485
= 9254 9255
spec 6991 5 6992
spec 9256 6763 9257
subst 9224 9225 9175 9253 9258
refl 9221
law 9260
subst 9223 9215 9175 9259 9261
+ 1 9218
= 9219 9263
= 9217 1
+ 218 8286
* 51 6788
+ 2505 9267
= 9268 1
+ 5 8286
+ 17 9267
= 9271 25
spec 56 6763 1260
refl 9270
law 9274
subst 9272 8286 6763 9273 9275
+ 1 9267
= 9268 9277
refl 9266
law 9279
subst 9278 218 5 7582 9280
subst 9269 9270 9170 9276 9281
spec 7589 6763 7595
subst 9265 9266 9170 9282 9283
refl 9216
law 9285
subst 9264 9214 9170 9284 9286
subst 9220 9221 9176 9262 9287
spec 9135 9170 9136
subst 9174 9216 9176 9288 9289
subst 9174 9176 8995 9213 9290
* 8707 8838
* 6932 8829
= 9293 7669
= 8829 1
* 6932 5
* 6271 17
= 9297 1
+ 218 148
+ 2505 146
= 9300 1
+ 5 148
+ 17 146
= 9303 25
refl 9302
law 9305
subst 9304 148 6763 7522 9306
+ 1 146
= 9300 9308
refl 9299
law 9310
subst 9309 218 5 7582 9311
subst 9301 9302 9170 9307 9312
spec 7690 5 7691
subst 9298 9299 9170 9313 9314
= 8829 8111
refl 8838
law 9317
subst 9316 237 6932 7158 9318
subst 9295 9296 9170 9315 9319
refl 9292
law 9321
subst 9294 8838 9170 9320 9322
* 1 8829
= 8982 9324
refl 8976
law 9326
subst 9325 168 8707 9156 9327
subst 8984 9292 9171 9323 9328
subst 8984 9171 8995 9291 9329
subst 8984 8995 8986 9169 9330
subst 8984 8986 2531 8992 9331
subst 8983 8976 2531 9332 9327
* 2793 1
= 9334 8856
= 1 8979
= 8979 1
* 419 237
* 9338 2531
* 426 418
* 9340 2793
* 1 2793
= 9341 9342
* 426 1
= 9344 8913
spec 66 419 1260
spec 9345 237 9346
refl 9339
law 9348
subst 9343 9338 2531 9347 9349
= 1 9341
* 9340 1
* 426 743
= 9352 9353
* 3060 1
* 272 59
= 9355 9356
all 9357
spec 86 419 1260
spec 9358 237 9359
spec 9354 2531 9360
subst 9351 9339 8977 9361 9349
subst 9337 9339 8796 9350 9362
refl 8977
law 9364
subst 9336 8977 8796 9363 9365
refl 8797
law 9367
subst 9335 8796 8977 9366 9368
subst 8981 2531 8976 9333 9369
* 8829 1
* 2576 9371
* 8982 9344
= 9372 9373
* 1398 59
* 272 1
* 740 9376
= 9375 9377
all 9378
* 4893 59
* 888 70
= 9380 9381
all 9382
all 9383
spec 547 168 1260
spec 9384 419 9385
spec 9379 8838 9386
spec 9374 8839 9387
subst 8975 8978 8797 9370 9388
refl 8860
law 9390
subst 8974 8860 8797 9389 9391
refl 8854
law 9393
subst 8973 8797 8860 9392 9394
subst 8859 8862 8845 8971 9395
+ 8851 1
= 8852 9397
refl 8850
law 9399
subst 9398 8795 8798 1260 9400
subst 8853 8854 8845 9396 9401
+ 8831 1
* 2794 9403
+ 8851 8949
= 9404 9405
* 8819 8
+ 8820 8955
= 9407 9408
all 9409
spec 74 2532 1260
spec 9410 8840 9411
spec 9406 1 9412
subst 8848 8850 8845 9402 9413
mp 8846 8847 9414
intro 9415
mp 8837 8842 9416
intro 9417
mp 8828 1260 9418
intro 9419
gen 9420
mp 8801 8817 9421
intro 9422
dne 9423
mp 8794 1260 9424
intro 9425
gen 9426
mp 8686 8785 9427
intro 9428
dne 9429
mp 8683 1260 9430
intro 9431
gen 9432
mp 570 1260 9433
intro 9434
dne 9435
intro 9436
intro 9437
intro 9438
intro 9439
gen 9440
gen 9441
gen 9442
gen 9443
mp 593 8673 9444
intro 9445
* 1019 69
= 9447 1
* 112 83
* 112 69
* 127 9450
= 9451 1
* 112 7093
* 146 148
= 1 9454
spec 9054 70 9055
refl 543
law 9457
subst 9455 543 9453 9456 9458
= 9451 6635
= 9450 1
* 17 148
= 1 9462
= 9462 1
= 9462 70
refl 7093
law 9466
subst 9465 70 8111 8235 9467
subst 9464 8616 8479 8637 9468
subst 9463 7093 8479 9469 9467
* 17 64
= 9024 1
* 1 69
= 9033 59
refl 9473
law 9475
subst 9474 69 6787 8384 9476
* 8111 5
spec 8227 5 8228
* 70 5
= 9045 8111
refl 9480
law 9482
subst 9481 70 8111 8235 9483
= 1 9045
spec 8210 5 8240
subst 9485 9480 9471 9486 9483
subst 9472 9480 9478 9484 9487
subst 9472 9478 9473 9479 9488
subst 9472 9473 8479 9477 9489
= 9450 485
refl 83
law 9492
subst 9491 59 64 8203 9493
subst 9461 9471 8479 9490 9494
subst 9461 8479 7093 9470 9495
refl 9449
law 9497
subst 9460 83 7093 9496 9498
subst 9452 9453 543 9459 9499
spec 7496 59 7499
subst 9448 9449 543 9500 9501
gen 9502
gen 9503
gen 9504
gen 9505
mp 548 9446 9506
intro 9507
spec 530 1 1260
mp 476 9509 1260
* 168 1
* 17 8108
s 9512
= 9511 9513
imp 9514 89
all 9515
imp 9516 89
s 59
* 6 9518
= 9519 534
spec 9515 9518 1260
s 64
* 193 9522
* 1 1
* 1 9524
s 9525
= 9523 9526
subst 4453 5 193 1260 4455
s 6
* 6 5
s 9530
* 9529 9531
= 9532 1
+ 9524 9525
+ 9524 9534
+ 9524 9535
+ 1 9536
+ 1 9537
+ 1 9538
+ 51 9539
+ 51 9540
* 193 193
* 193 9542
s 9543
* 6 6
* 6 9545
s 9546
= 1 9547
= 9547 1
+ 9540 51
+ 532 533
+ 532 9551
+ 532 9552
+ 5 9553
+ 5 9554
+ 5 9555
+ 51 9556
+ 9557 51
= 9558 1
+ 9539 51
+ 51 9560
+ 9556 51
+ 51 9562
= 9563 353
= 9562 1
+ 51 9538
+ 1 9566
spec 7625 9538 7627
+ 9538 51
+ 1 9569
+ 9555 51
+ 5 9571
= 9572 8
= 9571 1
+ 51 9537
+ 1 9575
spec 7625 9537 7627
+ 9537 51
+ 1 9578
+ 9554 51
+ 5 9580
= 9581 8
= 9580 1
+ 51 9536
+ 1 9584
spec 7625 9536 7627
+ 9536 51
+ 1 9587
+ 9553 51
+ 5 9589
= 9590 8
= 9589 1
+ 51 9535
+ 9524 9593
+ 532 353
+ 532 1
+ 51 9596
= 9595 9597
+ 8108 8
+ 8108 1
+ 5 9600
= 9599 9601
all 9602
spec 34 9524 1260
spec 9603 51 9604
spec 9598 9535 9605
+ 9535 51
+ 9524 9607
+ 9552 51
+ 532 9609
= 9610 9596
= 9609 1
+ 51 9534
+ 9524 9613
spec 9598 9534 9605
+ 9534 51
+ 9524 9616
+ 9551 51
+ 532 9618
= 9619 9596
= 9618 1
+ 51 9525
+ 9524 9622
spec 9598 9525 9605
+ 9525 51
+ 9524 9625
+ 533 51
+ 532 9627
= 9628 9596
+ 533 1
+ 1 533
= 9630 9631
spec 15 9525 1260
spec 9632 51 9633
refl 9626
law 9635
subst 9629 9625 9622 9634 9636
+ 9551 1
+ 532 9630
= 9638 9639
+ 8108 5
+ 9641 1
= 9642 9599
all 9643
spec 23 9524 1260
spec 9644 9525 9645
spec 9640 51 9646
subst 9621 9626 9623 9637 9647
subst 9621 9623 9613 9624 9648
refl 9617
law 9650
subst 9620 9616 9613 9649 9651
+ 9552 1
+ 532 9638
= 9653 9654
spec 9644 9534 9645
spec 9655 51 9656
subst 9612 9617 9614 9652 9657
subst 9612 9614 9593 9615 9658
refl 9608
law 9660
subst 9611 9607 9593 9659 9661
+ 9553 1
+ 532 9653
= 9663 9664
spec 9644 9535 9645
spec 9665 51 9666
subst 9592 9608 9594 9662 9667
subst 9592 9594 9584 9606 9668
refl 9588
law 9670
subst 9591 9587 9584 9669 9671
+ 9554 1
+ 5 9663
= 9673 9674
spec 22 9536 6072
spec 9675 51 9676
subst 9583 9588 9585 9672 9677
subst 9583 9585 9575 9586 9678
refl 9579
law 9680
subst 9582 9578 9575 9679 9681
+ 9555 1
+ 5 9673
= 9683 9684
spec 22 9537 6072
spec 9685 51 9686
subst 9574 9579 9576 9682 9687
subst 9574 9576 9566 9577 9688
refl 9570
law 9690
subst 9573 9569 9566 9689 9691
+ 9556 1
+ 5 9683
= 9693 9694
spec 22 9538 6072
spec 9695 51 9696
subst 9565 9570 9567 9692 9697
subst 9565 9567 9540 9568 9698
refl 9561
law 9700
subst 9564 9560 9540 9699 9701
+ 9557 1
+ 51 9693
= 9703 9704
spec 8158 9539 8159
spec 9705 51 9706
subst 9559 9561 9541 9702 9707
s 9540
= 1 9558
+ 9540 0
s 9711
+ 9557 0
s 9713
= 9714 193
add0 9540
law 9716
refl 9712
law 9718
subst 9715 9711 9540 9717 9719
addS 9540 0
law 9721
subst 9559 9712 9709 9720 9722
refl 9550
law 9724
subst 9710 9550 9709 9723 9725
= 9547 193
= 9546 1
+ 1 9524
+ 1 9729
+ 51 9730
* 353 9731
+ 5 532
+ 5 9733
+ 51 9734
* 6290 9735
= 9736 1
+ 1 9535
+ 9731 9738
+ 5 9552
+ 9735 9740
= 9741 1
+ 9730 9738
+ 51 9743
+ 9734 9740
+ 51 9745
= 9746 353
= 9745 1
+ 9729 9738
+ 1 9749
+ 9733 9740
+ 5 9751
= 9752 8
= 9751 1
+ 9524 9738
+ 1 9755
+ 532 9740
+ 5 9757
= 9758 8
+ 532 8
+ 5 9596
= 9760 9761
spec 9603 1 9604
spec 9762 9535 9763
refl 9756
law 9765
subst 9759 9755 9537 9764 9766
+ 9733 1
= 9768 9761
spec 22 9524 6072
spec 9769 9738 9770
subst 9754 9756 9538 9767 9771
refl 9750
law 9773
subst 9753 9749 9538 9772 9774
+ 9734 1
+ 5 9768
= 9776 9777
spec 22 9729 6072
spec 9778 9738 9779
subst 9748 9750 9539 9775 9780
refl 9744
law 9782
subst 9747 9743 9539 9781 9783
+ 9735 1
+ 51 9776
= 9785 9786
spec 8158 9730 8159
spec 9787 9738 9788
subst 9742 9744 9540 9784 9789
* 51 9731
* 1 9731
+ 9791 9792
* 51 9735
* 5 9735
+ 9794 9795
= 9796 1
+ 9731 9792
+ 9735 9795
= 9799 9785
= 9795 1
* 1 9730
+ 52 9802
* 5 9734
+ 6122 9804
= 9805 1
+ 1 9802
+ 5 9804
= 9808 8
= 9804 1
* 1 9729
+ 9524 9811
* 5 9733
+ 532 9813
= 9814 9596
* 5 8
+ 532 59
= 9816 9817
spec 73 1 6176
spec 9818 9524 9819
refl 9812
law 9821
subst 9815 9811 9534 9820 9822
spec 9818 9729 9819
subst 9810 9812 9535 9823 9824
refl 9807
law 9826
subst 9809 9802 9535 9825 9827
+ 1 9804
= 9805 9829
refl 9803
law 9831
subst 9830 52 1 6184 9832
subst 9806 9807 9738 9828 9833
spec 6191 9730 6192
subst 9801 9803 9738 9834 9835
refl 9798
law 9837
subst 9800 9792 9738 9836 9838
+ 1 9795
= 9796 9840
= 9794 1
* 51 9730
+ 8283 9843
* 51 9734
+ 8283 9845
= 9846 1
+ 51 9843
+ 51 9845
= 9849 353
= 9845 1
* 51 9729
+ 55 9852
* 51 9733
+ 218 9854
= 9855 1
+ 1 9852
+ 5 9854
= 9858 8
= 9854 1
* 51 9524
+ 55 9861
* 51 532
+ 218 9863
= 9864 1
+ 1 9861
+ 5 9863
= 9867 8
spec 56 9524 1260
refl 9866
law 9870
subst 9868 9861 9524 9869 9871
+ 1 9863
= 9864 9873
refl 9862
law 9875
subst 9874 55 1 6694 9876
subst 9865 9866 9729 9872 9877
spec 7593 1 7594
spec 7592 9524 9879
subst 9860 9862 9729 9878 9880
refl 9857
law 9882
subst 9859 9852 9729 9881 9883
+ 1 9854
= 9855 9885
refl 9853
law 9887
subst 9886 55 1 6694 9888
subst 9856 9857 9730 9884 9889
spec 7592 9729 9879
subst 9851 9853 9730 9890 9891
refl 9848
law 9893
subst 9850 9843 9730 9892 9894
+ 1 9845
= 9846 9896
refl 9844
law 9898
subst 9897 8283 51 8298 9899
subst 9847 9848 9731 9895 9900
spec 8305 9730 8306
subst 9842 9844 9731 9901 9902
refl 9793
law 9904
subst 9841 9791 9731 9903 9905
subst 9797 9798 9739 9839 9906
spec 6294 1 6295
spec 6293 9731 9908
subst 9737 9793 9739 9907 9909
subst 9737 9739 9540 9790 9910
* 353 9542
* 6290 9545
= 9913 6291
= 9545 1
* 353 353
* 6290 6290
= 9917 1
+ 353 9729
spec 8157 9729 8751
* 1 353
+ 8303 9921
* 51 6290
* 5 6290
+ 9923 9924
= 9925 1
+ 353 9921
+ 6290 9924
= 9928 8156
= 9924 1
+ 52 9524
+ 6122 532
+ 1 532
= 9932 9933
refl 9931
law 9935
subst 9934 52 1 6184 9936
spec 6191 1 6192
subst 9930 9931 9729 9937 9938
refl 9927
law 9940
subst 9929 9921 9729 9939 9941
+ 1 9924
= 9925 9943
= 9923 1
+ 8283 218
= 9946 1
+ 51 55
+ 51 218
= 9949 353
refl 9948
law 9951
subst 9950 55 1 6694 9952
+ 1 218
= 9946 9954
refl 8304
law 9956
subst 9955 8283 51 8298 9957
subst 9947 9948 353 9953 9958
spec 8305 1 8306
subst 9945 8304 353 9959 9960
refl 9922
law 9962
subst 9944 8303 353 9961 9963
subst 9926 9927 9919 9942 9964
spec 6293 353 9908
subst 9918 9922 9919 9965 9966
subst 9918 9919 9731 9920 9967
* 353 193
* 6290 6
= 9970 6291
refl 9969
law 9972
subst 9971 193 353 8774 9973
* 1 6
= 9545 9975
refl 9542
law 9977
subst 9976 193 353 8774 9978
subst 9915 9969 9916 9974 9979
subst 9915 9916 9731 9968 9980
refl 9912
law 9982
subst 9914 9542 9731 9981 9983
* 1 9545
= 9546 9985
refl 9543
law 9987
subst 9986 193 353 8774 9988
subst 9728 9912 9732 9984 9989
subst 9728 9732 9540 9911 9990
refl 9544
law 9992
subst 9727 9543 9540 9991 9993
subst 9549 9709 9550 9726 9994
subst 9549 9550 9541 9708 9995
subst 9548 9544 9541 9996 9993
+ 51 353
+ 51 9729
* 9998 9999
+ 51 6290
+ 51 9733
* 10001 10002
= 10003 1
+ 1 9738
+ 51 10005
+ 9999 10006
+ 5 9740
+ 51 10008
+ 10002 10009
= 10010 1
+ 9729 10006
+ 51 10012
+ 9733 10009
+ 51 10014
= 10015 353
= 10014 1
+ 9524 10006
+ 1 10018
+ 532 10009
+ 5 10020
= 10021 8
= 10020 1
+ 9524 10005
+ 51 10024
+ 532 10008
+ 51 10026
= 10027 353
= 10026 1
spec 9762 9738 9763
subst 10029 9756 9538 9767 10030
refl 10025
law 10032
subst 10028 10024 9538 10031 10033
spec 9598 10005 9605
subst 10023 10025 9566 10034 10035
refl 10019
law 10037
subst 10022 10018 9566 10036 10038
spec 9769 10006 9770
subst 10017 10019 9567 10039 10040
subst 10017 9567 9540 9568 10041
refl 10013
law 10043
subst 10016 10012 9540 10042 10044
+ 10002 1
+ 51 9768
= 10046 10047
spec 8158 9729 8159
spec 10048 10006 10049
subst 10011 10013 9541 10045 10050
* 51 9999
* 353 9999
+ 10052 10053
* 51 10002
* 6290 10002
+ 10055 10056
= 10057 1
+ 9999 10053
+ 10002 10056
= 10060 10046
= 10056 1
+ 1 9534
+ 9999 10063
+ 5 9551
+ 10002 10065
= 10066 1
+ 9729 10063
+ 51 10068
+ 9733 10065
+ 51 10070
= 10071 353
= 10070 1
+ 9524 10063
+ 1 10074
+ 532 10065
+ 5 10076
= 10077 8
spec 9762 9534 9763
refl 10075
law 10080
subst 10078 10074 9738 10079 10081
spec 9769 10063 9770
subst 10073 10075 10005 10082 10083
refl 10069
law 10085
subst 10072 10068 10005 10084 10086
spec 10048 10063 10049
subst 10067 10069 10006 10087 10088
* 1 9999
+ 10052 10090
* 5 10002
+ 10055 10092
= 10093 1
+ 9999 10090
+ 10002 10092
= 10096 10046
= 10092 1
+ 52 9811
+ 6122 9813
= 10100 1
+ 1 9811
+ 5 9813
= 10103 8
refl 10102
law 10105
subst 10104 9811 9534 9820 10106
+ 1 9813
= 10100 10108
refl 10099
law 10110
subst 10109 52 1 6184 10111
subst 10101 10102 10063 10107 10112
spec 6191 9729 6192
subst 10098 10099 10063 10113 10114
refl 10095
law 10116
subst 10097 10090 10063 10115 10117
+ 1 10092
= 10093 10119
= 10055 1
+ 8283 9852
+ 8283 9854
= 10123 1
+ 51 9852
+ 51 9854
= 10126 353
refl 10125
law 10128
subst 10127 9852 9729 9881 10129
= 10123 9885
refl 10122
law 10132
subst 10131 8283 51 8298 10133
subst 10124 10125 9999 10130 10134
spec 8305 9729 8306
subst 10121 10122 9999 10135 10136
refl 10091
law 10138
subst 10120 10052 9999 10137 10139
subst 10094 10095 10064 10118 10140
spec 6293 9999 9908
subst 10062 10091 10064 10141 10142
subst 10062 10064 10006 10089 10143
refl 10059
law 10145
subst 10061 10053 10006 10144 10146
+ 1 10056
= 10057 10148
refl 10054
law 10150
subst 10149 10052 9999 10137 10151
subst 10058 10059 10007 10147 10152
* 10001 1
+ 55 6291
= 10154 10155
spec 6294 353 6295
spec 10156 9999 10157
subst 10004 10054 10007 10153 10158
subst 10004 10007 9541 10051 10159
* 193 1
s 10161
* 9998 10162
* 10001 9531
= 10164 10154
= 9531 1
+ 9729 51
+ 9733 51
= 10168 1
+ 51 9524
+ 1 10170
spec 7625 9524 7627
+ 9524 51
+ 1 10173
+ 532 51
+ 5 10175
= 10176 8
= 9596 9933
spec 15 9524 1260
spec 10178 51 10179
refl 10174
law 10181
subst 10177 10173 10170 10180 10182
spec 9769 51 9770
subst 10169 10174 10171 10183 10184
subst 10169 10171 9999 10172 10185
s 9729
= 1 10168
+ 9729 0
s 10189
+ 9733 0
s 10191
= 10192 193
add0 9729
law 10194
refl 10190
law 10196
subst 10193 10189 9729 10195 10197
addS 9729 0
law 10199
subst 10169 10190 10187 10198 10200
refl 10167
law 10202
subst 10188 10167 10187 10201 10203
= 9531 193
= 9530 1
* 353 1
* 6290 5
= 10208 1
+ 55 9524
+ 218 532
= 10211 9933
refl 10210
law 10213
subst 10212 55 1 6694 10214
spec 6293 1 9908
subst 10209 10210 9729 10215 10216
= 9530 64
refl 10161
law 10219
subst 10218 193 353 8774 10220
subst 10206 10207 9729 10217 10221
refl 10162
law 10223
subst 10205 10161 9729 10222 10224
subst 10166 10187 10167 10204 10225
subst 10166 10167 9999 10186 10226
refl 10163
law 10228
subst 10165 10162 9999 10227 10229
* 1 9531
= 9532 10231
s 193
= 9529 1
+ 353 51
+ 6290 51
= 10236 1
+ 51 8755
+ 51 8723
= 10239 353
refl 10238
law 10241
subst 10240 8755 353 8757 10242
spec 8157 51 8751
subst 10237 10238 9998 10243 10244
s 353
= 1 10236
+ 353 0
s 10248
+ 6290 0
s 10250
= 10251 193
add0 353
law 10253
refl 10249
law 10255
subst 10252 10248 353 10254 10256
addS 353 0
law 10258
subst 10237 10249 10246 10257 10259
refl 10235
law 10261
subst 10247 10235 10246 10260 10262
= 9529 193
refl 10233
law 10265
subst 10264 193 353 8774 10266
subst 10234 10246 10235 10263 10267
subst 10234 10235 9998 10245 10268
* 10233 10162
refl 10270
law 10271
subst 10232 10233 9998 10269 10272
subst 9533 10163 10000 10230 10273
subst 9533 10000 9541 10160 10274
subst 9533 9541 9544 9997 10275
subst 9527 193 5 9528 10276
mp 9520 9521 10277
intro 10278
mp 9517 1260 10279
intro 10280
gen 10281
mp 196 9510 10282
intro 10283
dne 10284
intro 10285
gen 10286
mp 540 9508 10287
intro 10288
spec 198 1 1260
= 0 1
imp 10291 89
imp 476 10292
spec 189 0 1260
spec 10293 1 10294
mp 476 10295 1260
subst 3017 1 0 1260 3019
mp 10291 10296 10297
intro 10298
mp 192 10290 10299
intro 10300
gen 10301
mp 531 10289 10302
intro 10303
= 8 237
imp 10305 89
all 10306
imp 10307 89
imp 10308 515
imp 476 10309
all 10310
imp 10311 519
imp 10312 89
imp 10313 89
imp 476 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 527 10319
all 10320
= 8 0
imp 10322 89
all 10323
imp 10324 89
imp 10325 515
imp 476 10326
all 10327
imp 10328 200
imp 10329 89
imp 10330 89
imp 476 10331
imp 10332 89
imp 10333 89
all 10334
imp 10335 89
ind 527
= 59 168
imp 10338 89
all 10339
imp 10340 89
imp 10325 10341
imp 476 10342
all 10343
imp 102 89
imp 10344 10345
imp 10346 89
imp 10347 89
imp 357 10348
imp 10349 89
spec 10334 193 1260
mp 357 1260 8688
= 353 0
imp 10353 89
all 10354
imp 10355 89
spec 181 0 1260
imp 108 476
imp 472 10358
all 10359
spec 125 51 1260
spec 10360 1 10361
spec 10359 0 10362
mp 476 10363 1260
mp 10325 10364 1260
mp 10356 10357 10365
intro 10366
dne 10367
intro 10368
intro 10369
gen 10370
mp 10344 1260 10371
mp 102 10372 4688
intro 10373
mp 10347 10352 10374
intro 10375
mp 10350 10351 10376
intro 10377
mp 10336 10337 10378
= 8 418
imp 10380 89
all 10381
imp 10382 89
imp 10383 515
imp 476 10384
all 10385
imp 807 89
imp 10386 10387
imp 10388 89
imp 10389 89
imp 476 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
* 5 168
= 353 10396
imp 10397 89
all 10398
imp 10399 89
* 17 237
= 59 10401
imp 10402 89
all 10403
imp 10404 89
imp 10308 10405
imp 476 10406
all 10407
= 113 10396
imp 10409 89
all 10410
imp 10411 89
imp 10412 89
imp 10408 10413
imp 10414 89
imp 10415 89
imp 10400 10416
imp 10417 89
spec 10393 9975 1260
= 353 168
imp 10420 89
all 10421
imp 10422 89
spec 483 1 1260
spec 482 6 10424
mp 476 10425 1260
spec 357 5 1260
mp 10423 10426 10427
mp 10400 1260 10428
= 1 168
imp 10430 89
= 70 112
imp 10432 89
all 10433
imp 10434 89
= 70 148
imp 10436 89
all 10437
imp 10438 89
imp 10435 10439
spec 496 1 1260
spec 495 5 10441
spec 10440 168 10442
imp 556 607
imp 476 10444
spec 10445 1 1260
mp 476 10446 1260
spec 498 17 2969
spec 209 168 2967
mp 10308 10449 1260
mp 10431 10450 1260
mp 362 10448 10451
mp 511 10447 10452
mp 515 10443 10453
mp 10405 1260 10454
intro 10455
= 64 10396
spec 10403 5 1260
= 8111 10401
subst 3017 1 168 1260 3019
* 1 237
= 363 10461
spec 66 168 1260
spec 10462 5 10463
subst 10459 168 1 10460 10464
mp 10457 10458 10465
intro 10466
mp 10405 1260 10467
intro 10468
mp 10431 10456 10469
intro 10470
dne 10471
intro 10472
intro 10473
gen 10474
mp 10408 1260 10475
= 8 10396
imp 10477 89
all 10478
imp 10479 89
spec 3747 1 3748
spec 5597 9975 10481
mp 121 10482 1260
spec 506 1 1260
spec 505 6 10484
mp 10423 10485 10427
mp 10480 10483 10486
mp 10412 10476 10487
intro 10488
mp 10415 10429 10489
intro 10490
mp 10418 10419 10491
intro 10492
intro 10493
mp 121 1260 1260
intro 10495
intro 10496
mp 520 1260 10497
intro 10498
dne 10499
mp 121 10494 10500
intro 10501
mp 518 1260 1260
intro 10503
intro 10504
mp 520 1260 10505
intro 10506
dne 10507
mp 518 10502 10508
intro 10509
mp 521 1260 1260
intro 10511
intro 10512
mp 523 1260 10513
intro 10514
dne 10515
mp 521 10510 10516
intro 10517
mp 523 1260 3947
intro 10519
dne 10520
mp 476 10518 10521
intro 10522
mp 524 10523 1260
mp 10395 1260 10524
intro 10525
gen 10526
mp 526 1260 10527
intro 10528
dne 10529
intro 10530
gen 10531
mp 10321 10379 10532
gen 10533
mp 529 10304 10534
intro 10535
+ 6125 1
= 10537 69
imp 10538 89
all 10539
imp 10540 89
= 25 6125
imp 10542 89
all 10543
imp 10544 89
= 113 6977
imp 10546 89
all 10547
imp 10548 89
+ 6977 1
= 10550 5
imp 10551 89
all 10552
imp 10553 89
imp 10554 121
imp 10549 10555
spec 5598 6122 5599
spec 10556 59 10557
= 5 6122
spec 5438 6122 5439
= 1 6125
refl 6122
law 10562
subst 10561 6122 5 6148 10563
mp 10559 10560 10564
mp 10545 10558 10565
= 10550 148
imp 10567 89
all 10568
imp 10569 89
imp 476 10570
imp 7816 10571
= 147 6988
imp 10573 89
all 10574
imp 10575 89
imp 108 10576
imp 5648 10577
all 10578
= 3459 112
imp 10580 89
all 10581
imp 10582 89
* 244 17
+ 10584 1
= 10585 148
imp 10586 89
all 10587
imp 10588 89
imp 108 10589
imp 10583 10590
all 10591
all 10592
spec 157 5 1260
spec 10593 5 10594
spec 10579 51 10595
spec 10572 1 10596
mp 3982 10597 3984
mp 476 10598 1260
mp 10541 10566 10599
intro 10600
gen 10601
gen 10602
mp 507 10536 10603
intro 10604
+ 8725 1
= 10606 8723
imp 10607 89
all 10608
imp 10609 89
= 6855 18
imp 10611 89
all 10612
imp 10613 89
imp 10614 5595
all 10615
spec 166 5 1260
spec 10616 1 10617
spec 164 51 10618
= 169 8723
imp 10620 89
all 10621
imp 10622 89
= 10606 168
imp 10624 89
all 10625
imp 10626 89
+ 7140 1
= 10628 237
imp 10629 89
all 10630
imp 10631 89
= 10628 5
imp 10633 89
all 10634
imp 10635 89
imp 4040 10636
imp 10632 10637
+ 6303 1
= 10639 17
imp 10640 89
all 10641
imp 10642 89
= 10639 5
imp 10644 89
all 10645
imp 10646 89
imp 108 10647
imp 10643 10648
all 10649
spec 125 8723 1260
spec 10650 6 10651
spec 10638 8755 10652
= 8723 6
imp 8727 10636
spec 110 8723 1260
spec 10655 6 10656
refl 6
law 10658
subst 10430 6 6290 8744 10659
subst 8727 6290 6 10660 8724
mp 10654 10657 10661
mp 10627 10653 10662
= 7 8723
imp 10664 89
all 10665
imp 10666 89
= 837 168
imp 10668 89
all 10669
imp 10670 89
imp 186 4040
imp 10671 10672
spec 4049 193 4050
spec 10673 8755 10674
mp 173 10675 1260
= 193 8755
imp 8754 186
spec 110 193 1260
spec 10678 8755 10679
subst 8758 8755 353 8757 8772
subst 8754 353 8755 10681 8774
mp 10677 10680 10682
mp 10667 10676 10683
mp 10623 10663 10684
mp 10610 10619 10685
intro 10686
gen 10687
gen 10688
mp 500 10605 10689
intro 10690
= 6635 541
imp 10692 89
all 10693
imp 10694 89
* 112 64
= 10696 69
spec 10693 64 1260
* 127 6787
= 10699 1
* 485 5
* 6988 17
= 10702 8111
refl 10701
law 10704
subst 10703 485 17 1260 10705
= 1 10702
spec 7497 1 7498
spec 7023 5 10708
subst 10707 10701 10696 10709 10705
subst 10700 10701 69 10706 10710
mp 10697 10698 10711
intro 10712
mp 10695 1260 10713
intro 10714
gen 10715
mp 488 1260 10716
intro 10717
dne 10718
intro 10719
gen 10720
gen 10721
gen 10722
mp 497 10691 10723
intro 10724
+ 8283 1
= 10726 69
imp 10727 89
all 10728
imp 10729 89
= 353 8283
imp 10731 89
all 10732
imp 10733 89
= 10726 5
imp 10735 89
all 10736
imp 10737 89
imp 10738 476
imp 10734 10739
spec 10360 8283 10361
spec 10740 59 10741
= 51 8283
= 51 1
imp 10744 476
spec 110 51 1260
spec 10745 8283 10746
= 1 8283
refl 8283
law 10749
subst 10748 8283 51 8298 10750
mp 10743 10747 10751
mp 10734 10742 10752
= 10726 148
imp 10754 89
all 10755
imp 10756 89
imp 476 10757
imp 669 10758
= 5667 6988
imp 10760 89
all 10761
imp 10762 89
imp 108 10763
imp 552 10764
all 10765
spec 5682 5 5683
spec 10766 51 10767
spec 10759 1 10768
mp 472 10769 1260
mp 476 10770 1260
mp 10730 10753 10771
intro 10772
intro 10773
gen 10774
gen 10775
mp 484 10725 10776
intro 10777
imp 3282 89
all 10779
imp 2234 89
all 10781
imp 10782 89
= 426 393
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 382 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
all 10793
spec 410 112 1260
spec 10794 17 10795
spec 10783 1 10796
imp 1397 89
imp 2819 89
all 10799
imp 702 89
all 10801
imp 10802 89
imp 4801 89
all 10804
imp 10805 89
all 10806
spec 410 127 1260
spec 10807 112 10808
spec 10803 17 10809
imp 1667 89
all 10811
imp 10812 89
imp 119 508
imp 10814 89
all 10815
imp 10816 89
spec 416 5 1260
spec 10817 1 10818
imp 1805 89
all 10820
imp 10821 89
spec 10820 1 1260
= 735 978
imp 10824 89
all 10825
imp 10826 89
+ 983 127
= 272 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 10827 10833
imp 10834 89
= 135 1
imp 10836 89
= 13 112
imp 10837 10838
imp 10839 89
imp 1007 10840
imp 10841 89
imp 10842 89
imp 10835 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
spec 1665 17 1260
= 837 421
imp 10850 89
all 10851
imp 10852 89
+ 427 112
= 426 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 10853 10859
imp 10860 89
imp 2697 413
imp 10862 89
imp 10863 89
imp 10861 10864
imp 10865 89
spec 10846 5 1260
mp 10861 1260 1260
mp 2697 1260 1260
mp 412 10869 1260
intro 10870
mp 10863 10868 10871
intro 10872
mp 10866 10867 10873
intro 10874
mp 10848 10849 10875
intro 10876
mp 1667 10823 10877
intro 10878
mp 10822 1260 10879
intro 10880
gen 10881
mp 414 10819 10882
intro 10883
dne 10884
mp 10813 1260 10885
intro 10886
gen 10887
mp 10800 10810 10888
intro 10889
dne 10890
mp 10798 1260 10891
intro 10892
gen 10893
mp 10780 10797 10894
intro 10895
dne 10896
gen 10897
gen 10898
gen 10899
gen 10900
mp 468 10778 10901
intro 10902
imp 115 564
imp 10904 89
all 10905
imp 10906 89
spec 10905 1 1260
intro 1260
mp 412 10908 10909
intro 10910
mp 10907 1260 10911
intro 10912
gen 10913
mp 203 5436 10914
intro 10915
dne 10916
mp 415 1260 10917
intro 10918
mp 105 1260 1260
intro 10920
dne 10921
intro 10922
mp 412 10908 10923
intro 10924
mp 10907 1260 10925
intro 10926
gen 10927
mp 107 1260 10928
intro 10929
dne 10930
mp 415 1260 10931
intro 10932
mp 200 10919 10933
intro 10934
dne 10935
gen 10936
gen 10937
mp 417 10903 10938
intro 10939
imp 391 89
all 10941
= 4706 17
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
imp 788 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
* 193 5
spec 375 10953 1260
spec 10952 17 10954
imp 796 89
all 10956
imp 10957 89
spec 10956 1 1260
imp 4713 796
* 573 1
+ 10961 5
= 10962 419
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 2225 10967
imp 10968 89
imp 10969 2234
all 10970
= 384 426
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 382 10976
imp 10977 89
imp 10978 10790
all 10979
all 10980
spec 404 112 1260
spec 10981 17 10982
spec 10971 5 10983
spec 10960 1 10984
mp 391 10985 1260
mp 400 10959 10986
intro 10987
mp 10958 1260 10988
intro 10989
gen 10990
mp 10942 10955 10991
intro 10992
dne 10993
gen 10994
gen 10995
gen 10996
mp 411 10940 10997
intro 10998
mp 390 1260 4832
intro 11000
dne 11001
mp 382 1260 11002
mp 388 1260 1260
intro 11004
intro 11005
mp 390 1260 11006
intro 11007
dne 11008
spec 248 1 1260
= 244 1
= 1 4845
subst 11012 384 127 1260 4856
subst 11011 384 393 4857 11013
mp 394 11010 11014
intro 11015
mp 250 1260 11016
intro 11017
gen 11018
mp 387 11009 11019
intro 11020
dne 11021
mp 397 11003 11022
intro 11023
intro 11024
gen 11025
gen 11026
gen 11027
gen 11028
mp 405 10999 11029
intro 11030
= 364 168
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
imp 362 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 374 11041
all 11042
= 7 168
imp 11044 89
all 11045
imp 11046 89
+ 9511 5
= 11048 0
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 11047 11053
imp 11054 89
imp 11055 89
all 11056
imp 11057 89
ind 374
+ 58 0
= 11060 0
imp 11061 89
all 11062
imp 11063 89
imp 11064 89
imp 357 11065
imp 11066 89
spec 11056 0 1260
* 193 0
+ 11069 0
= 11070 0
spec 11062 0 1260
* 6 0
+ 11073 0
= 11074 1
mul0 193
law 11076
add0 11069
law 11078
subst 11075 11069 0 11077 11079
mp 11071 11072 11080
intro 11081
mp 11064 10352 11082
intro 11083
mp 11067 11068 11084
intro 11085
mp 11058 11059 11086
+ 743 5
= 11088 237
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 7790 11093
imp 11094 89
imp 11095 89
all 11096
imp 11097 89
mp 368 1260 1260
intro 11099
intro 11100
mp 370 1260 11101
intro 11102
dne 11103
+ 4897 5
= 11105 418
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 1157 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
= 6 237
imp 11116 89
s 168
+ 11118 1
= 11119 418
imp 11120 89
all 11121
imp 11122 89
+ 743 168
= 11124 237
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11123 11129
imp 11130 89
spec 11113 6 1260
imp 8722 89
= 2850 5
imp 11134 89
all 11135
imp 11136 89
imp 11133 11137
imp 4040 11138
spec 210 6 1260
spec 11139 237 11140
mp 3990 11141 1260
mp 11117 11142 1260
mp 11123 1260 11143
+ 363 6
= 11145 168
spec 11126 1 1260
+ 740 168
= 11148 1
s 364
s 4879
= 11151 193
refl 11150
law 11153
subst 11152 364 17 1260 11154
addS 363 5
law 11156
subst 11149 11150 168 11155 11157
mp 11146 11147 11158
intro 11159
mp 11128 11144 11160
intro 11161
mp 11131 11132 11162
intro 11163
mp 11115 1260 11164
intro 11165
+ 743 0
= 11167 237
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 5656 11172
imp 11173 89
spec 11113 0 1260
spec 357 112 1260
mp 5656 1260 11176
* 237 193
+ 11178 0
= 11179 168
spec 11169 193 1260
+ 5327 0
= 11182 1
+ 363 237
= 5167 1
+ 64 1
+ 64 168
= 11186 11187
= 1 418
subst 10430 6 237 1260 10659
refl 237
law 11191
subst 11189 237 6 11190 11192
+ 58 6
refl 11194
law 11195
subst 11188 6 237 11193 11196
subst 11185 11145 168 11158 11197
mulS 237 1
law 11199
add0 11178
law 11201
subst 11183 11178 11184 11200 11202
subst 11183 11184 168 11198 11203
mp 11180 11181 11204
intro 11205
mp 11171 11177 11206
intro 11207
mp 11174 11175 11208
intro 11209
mp 11115 1260 11210
intro 11211
mp 11117 11166 11212
intro 11213
dne 11214
mp 11115 1260 11215
intro 11216
gen 11217
mp 367 11104 11218
intro 11219
dne 11220
intro 11221
mp 370 1260 5056
intro 11223
dne 11224
mp 362 11222 11225
mp 11098 1260 11226
intro 11227
gen 11228
mp 373 1260 11229
intro 11230
dne 11231
intro 11232
gen 11233
mp 11043 11087 11234
gen 11235
mp 376 11031 11236
intro 11237
imp 97 357
spec 175 0 1260
spec 11239 1 11240
mp 97 11241 7772
gen 11242
mp 358 11238 11243
intro 11244
= 51 225
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 223 11250
imp 11251 89
= 51 246
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 243 11257
imp 11258 89
= 169 8819
imp 11260 89
all 11261
imp 11262 89
* 1 8819
+ 11264 17
= 255 11265
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 11263 11270
imp 11271 89
imp 11272 1431
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
= 51 316
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 314 11285
imp 11286 89
imp 11287 89
imp 11280 11288
imp 11289 89
imp 11290 89
imp 11259 11291
imp 11292 89
imp 11293 89
all 11294
imp 11295 89
imp 11296 89
all 11297
imp 11298 89
imp 236 11299
all 11300
imp 11301 89
imp 11252 11302
imp 11303 89
imp 11304 89
imp 11252 11305
imp 11306 89
imp 11307 89
all 11308
imp 11309 89
spec 347 51 1260
s 8283
= 217 11312
imp 11313 89
all 11314
imp 11315 89
* 1 11312
+ 11317 51
= 51 11318
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
imp 11316 11323
imp 11324 89
* 237 51
s 11326
= 169 11327
imp 11328 89
all 11329
imp 11330 89
* 1 11327
+ 11332 17
= 51 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11331 11338
imp 11339 89
* 308 51
s 11341
= 307 11342
imp 11343 89
all 11344
imp 11345 89
* 1 11342
+ 11347 69
= 51 11348
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11346 11353
imp 11354 89
imp 11355 89
imp 1018 11356
imp 11357 89
imp 11358 89
imp 11340 11359
imp 11360 89
imp 11361 89
all 11362
imp 11363 89
imp 11364 89
all 11365
imp 11366 89
imp 236 11367
all 11368
imp 11369 89
imp 11325 11370
imp 11371 89
imp 11372 89
imp 11325 11373
imp 11374 89
spec 11308 51 1260
= 216 11312
= 216 1
= 217 5
imp 11379 89
all 11380
imp 11381 89
imp 11378 11382
spec 110 216 1260
spec 11383 11312 11384
+ 51 51
= 1 11312
= 11312 1
= 1 11386
= 11386 1
+ 51 0
s 11391
= 11392 193
add0 51
law 11394
refl 11392
law 11396
subst 11393 11391 51 11395 11397
addS 51 0
law 11399
subst 11390 11392 216 11398 11400
refl 11386
law 11402
subst 11389 11386 216 11401 11403
= 11312 193
refl 11312
law 11406
subst 11405 8283 51 8298 11407
subst 11388 216 11386 11404 11408
subst 11387 11312 11386 11409 11407
subst 11378 11386 11312 11410 11404
mp 11377 11385 11411
mp 11316 1260 11412
* 0 11312
+ 11414 51
= 51 11415
spec 11320 0 1260
= 1 11415
= 11415 1
+ 0 51
spec 3 51 1260
= 11415 8755
= 11414 1
* 0 11386
spec 49 11386 1260
= 11414 48
refl 11414
law 11427
subst 11426 11312 11386 11409 11428
subst 11423 11424 0 11425 11429
refl 11415
law 11431
subst 11422 11414 0 11430 11432
subst 11419 11420 51 11421 11433
subst 11418 11415 51 11434 11432
mp 11416 11417 11435
intro 11436
mp 11322 11413 11437
intro 11438
mp 11325 1260 11439
mp 11369 11440 7778
intro 11441
mp 11372 11440 11442
intro 11443
mp 11375 11376 11444
intro 11445
mp 11310 11311 11446
intro 11447
gen 11448
gen 11449
gen 11450
mp 352 11245 11451
intro 11452
spec 4049 1 4050
spec 7766 5 11454
spec 4422 1 4423
mp 108 11456 1260
mp 187 11457 1260
mp 186 11455 11458
mp 204 11459 1260
mp 4031 4032 11460
intro 11461
dne 11462
intro 11463
intro 11464
gen 11465
gen 11466
mp 215 11453 11467
intro 11468
mp 192 10290 1260
= 735 112
imp 11471 89
all 11472
imp 11473 89
spec 11472 1 1260
+ 418 5
= 11476 1
= 1 133
refl 135
law 11479
subst 11478 135 17 1260 11480
subst 5940 17 135 11481 5947
= 11476 128
+ 51 3754
+ 112 193
+ 127 6
= 1 11486
= 11486 1
+ 112 353
+ 127 6290
= 11490 1
+ 51 113
+ 51 3564
= 11493 353
spec 6528 1 6529
refl 11492
law 11496
subst 11494 113 3754 11495 11497
+ 127 353
+ 51 128
= 11499 11500
spec 6540 51 6541
spec 11501 1 11502
subst 11491 11492 11484 11498 11503
= 11486 128
refl 11485
law 11506
subst 11505 193 353 8774 11507
subst 11488 11489 11484 11504 11508
subst 11487 11485 11484 11509 11507
+ 6932 1
+ 6271 5
= 11512 1
+ 6271 1
= 11514 11500
spec 8158 112 8159
spec 11515 1 11516
subst 11513 11492 11484 11498 11517
= 11476 13
refl 837
law 11520
subst 11519 237 6932 7158 11521
subst 11477 11511 11484 11518 11522
subst 11477 11484 11485 11510 11523
subst 11483 193 5 9528 11524
subst 11477 135 17 11482 11525
mp 7761 11475 11526
intro 11527
mp 11474 1260 11528
intro 11529
gen 11530
mp 196 11470 11531
intro 11532
dne 11533
mp 7764 1260 11534
intro 11535
= 112 1
= 112 113
= 1 7144
refl 8730
law 11540
subst 11539 8730 17 9146 11541
subst 11538 0 1 10297 11542
subst 11537 25 5 1260 11543
mp 37 1260 11544
intro 11545
dne 11546
mp 7764 1260 11547
intro 11548
mp 192 11536 11549
intro 11550
dne 11551
mp 7764 1260 11552
intro 11553
gen 11554
mp 107 1260 11555
intro 11556
dne 11557
intro 11558
intro 11559
gen 11560
gen 11561
mp 211 11469 11562
intro 11563
imp 186 89
= 8 168
imp 11566 89
all 11567
imp 11568 89
imp 11565 11569
all 11570
imp 206 11571
all 11572
imp 97 89
imp 11574 10325
all 11575
ind 206
mp 97 1260 7772
intro 11578
dne 11579
intro 11580
gen 11581
mp 11576 11577 11582
= 25 237
imp 11584 89
all 11585
imp 11586 89
spec 175 1 1260
spec 174 17 11588
imp 10387 556
spec 11590 1 1260
= 735 6
imp 11592 89
all 11593
imp 11594 89
imp 807 11595
spec 175 17 1260
spec 11596 1 11597
mp 121 11598 1260
subst 2898 193 5 9528 11599
mp 7764 1260 11600
intro 11601
mp 519 11591 11602
mp 511 11589 11603
subst 10383 193 5 9528 11604
mp 11587 1260 11605
intro 11606
gen 11607
mp 196 11470 11608
intro 11609
dne 11610
mp 11569 1260 11611
intro 11612
spec 97 6 1260
subst 10308 0 1 10297 11614
mp 11569 1260 11615
intro 11616
mp 192 11613 11617
intro 11618
dne 11619
intro 11620
gen 11621
intro 11622
gen 11623
mp 11573 11583 11624
mp 207 11564 11625
intro 11626
= 193 0
imp 11628 89
= 6 193
imp 11630 89
all 11631
imp 11632 89
imp 11629 11633
imp 198 11634
all 11635
= 0 0
imp 11637 89
= 0 193
imp 11639 89
all 11640
imp 11641 89
imp 11638 11642
ind 198
refl 0
law 11645
mp 11637 1260 11646
intro 11647
dne 11648
intro 11649
mp 11643 11644 11650
= 193 193
spec 11631 1 1260
refl 193
law 11654
mp 11652 11653 11655
intro 11656
intro 11657
intro 11658
gen 11659
mp 11636 11651 11660
mp 199 11627 11661
intro 11662
mp 186 11455 1260
spec 110 1 1260
spec 109 5 11665
subst 4453 5 1 1260 4455
mp 3017 11666 11667
mp 204 11664 11668
mp 4031 4032 11669
intro 11670
intro 11671
gen 11672
gen 11673
mp 190 11663 11674
intro 11675
nz 1
law 11677
+ 5 193
= 11679 8728
+ 1 6
= 11681 8760
= 6 0
imp 11682 11683
+ 1 168
= 11685 13
= 168 5
imp 11686 11687
all 11688
spec 46 193 1260
spec 11689 0 11690
spec 11684 5 11691
+ 17 6
= 11693 1
= 1 8730
refl 8728
law 11696
subst 11695 8728 5 8734 11697
subst 8706 5 8728 11698 1260
+ 17 6290
= 11700 1
+ 17 353
= 11702 8716
spec 6381 51 6382
spec 11703 1 11704
subst 11701 7624 8703 8714 11705
= 11693 25
refl 11679
law 11708
subst 11707 193 353 8774 11709
subst 11694 7623 8703 11706 11710
subst 11694 8703 7 8749 11711
subst 11694 7 8728 11699 11712
mp 11680 11692 11713
mp 11628 11678 11714
mp 89 1260 11715
intro 11716
gen 11717
mp 179 1260 11718
intro 11719
dne 11720
intro 11721
gen 11722
mp 182 11676 11723
intro 11724
spec 10669 1 1260
+ 237 5
= 11727 193
= 1 135
refl 25
law 11730
subst 11729 25 5 1260 11731
subst 4453 5 25 11732 4455
= 11727 1
+ 51 42
s 25
s 135
= 1 11737
= 11737 1
+ 42 51
+ 5 112
+ 11741 51
= 11742 1
+ 1 8707
spec 7625 17 7627
+ 1 8725
+ 5 7140
= 11747 8
refl 11746
law 11749
subst 11748 8725 8707 9141 11750
+ 11741 1
= 11752 6379
spec 22 17 6072
spec 11753 51 11754
subst 11743 11746 11744 11751 11755
subst 11743 11744 11735 11745 11756
s 42
= 1 11742
+ 42 0
s 11760
+ 11741 0
s 11762
= 11763 193
add0 42
law 11765
refl 11761
law 11767
subst 11764 11760 42 11766 11768
addS 42 0
law 11770
subst 11743 11761 11758 11769 11771
refl 11740
law 11773
subst 11759 11740 11758 11772 11774
= 11737 193
spec 3755 1 3756
refl 11736
law 11778
subst 11776 25 42 11777 11779
subst 11739 11758 11740 11775 11780
subst 11739 11740 11735 11757 11781
subst 11738 11736 11735 11782 11779
+ 6932 5
= 11784 1
+ 51 135
= 11786 353
refl 8716
law 11788
subst 11787 25 42 11777 11789
= 11511 11492
spec 8158 17 8159
spec 11791 1 11792
subst 11785 8716 11735 11790 11793
= 11727 13
refl 169
law 11796
subst 11795 168 8707 9156 11797
subst 11734 8715 11735 11794 11798
subst 11734 11735 11736 11783 11799
subst 11728 25 5 11733 11800
mp 170 11726 11801
intro 11802
mp 10671 1260 11803
intro 11804
gen 11805
mp 107 1260 11806
intro 11807
dne 11808
intro 11809
gen 11810
gen 11811
mp 176 11725 11812
intro 11813
spec 130 1 1260
+ 113 5
= 11816 18
= 6855 113
= 3564 112
imp 11818 11819
= 3406 8
= 3405 5
imp 11821 11822
all 11823
spec 40 113 1260
spec 11824 17 11825
spec 11820 5 11826
+ 3564 17
= 11828 1
+ 1 11741
+ 133 5
= 1 11831
= 11831 1
+ 17 127
+ 11834 5
= 11835 1
+ 5 3754
spec 32 112 6397
+ 17 3564
= 11839 25
refl 6379
law 11841
subst 11840 113 3754 11495 11842
+ 11834 1
+ 17 128
= 11844 11845
spec 6029 112 6030
spec 11846 1 11847
subst 11836 6379 11837 11843 11848
subst 11836 11837 11830 11838 11849
= 11831 13
spec 6528 5 6529
refl 159
law 11853
subst 11851 135 11741 11852 11854
subst 11833 11752 11830 11850 11855
subst 11832 159 11830 11856 11854
+ 3754 5
+ 5 127
+ 11859 17
= 11860 1
+ 1 135
+ 5 133
= 11863 8
refl 11862
law 11865
subst 11864 135 11741 11852 11866
+ 11859 1
= 11868 6549
spec 22 112 6072
spec 11869 5 11870
subst 11861 11862 11830 11867 11871
= 11828 42
refl 11816
law 11874
subst 11873 113 3754 11495 11875
subst 11829 11858 11830 11872 11876
subst 11829 11830 159 11857 11877
subst 11829 159 18 1260 11878
mp 11817 11827 11879
mp 114 11815 11880
intro 11881
mp 132 1260 11882
intro 11883
gen 11884
mp 162 1260 11885
intro 11886
dne 11887
intro 11888
gen 11889
gen 11890
gen 11891
mp 167 11814 11892
intro 11893
+ 1668 1
= 11895 146
imp 11896 89
all 11897
imp 11898 89
* 419 127
+ 11900 1
= 11901 1668
imp 11902 89
all 11903
imp 11904 89
+ 6763 6635
+ 1668 11906
= 11907 146
spec 11903 11906 1260
+ 6788 64
+ 11900 11910
= 11911 7281
= 1 5910
refl 651
law 11914
subst 11913 651 127 1260 11915
subst 4847 127 651 11916 4849
* 5910 5
+ 6788 11918
+ 11900 11919
* 5910 1
= 11920 11921
= 1 3564
refl 113
law 11924
subst 11923 113 17 1260 11925
subst 5940 17 113 11926 5947
= 11920 1
+ 6763 6903
+ 5953 11929
+ 64 11930
* 651 113
* 5910 3564
= 1 11933
= 11933 1
+ 5 244
* 11936 3754
+ 17 419
* 11938 11859
= 11939 1
+ 64 6763
+ 5953 6903
+ 11941 11942
+ 6787 6788
* 127 419
+ 5972 11945
+ 11944 11946
= 11947 1
+ 6763 11942
+ 64 11949
+ 6788 11946
+ 6787 11951
= 11952 6806
+ 6788 5999
+ 5972 8143
= 11954 11955
spec 9200 5953 9201
spec 11956 6903 11957
refl 11950
law 11959
subst 11953 11949 11930 11958 11960
+ 11944 1
+ 6787 8143
= 11962 11963
spec 6923 6763 6924
spec 11964 11942 11965
subst 11948 11950 11931 11961 11966
* 5 3754
* 244 3754
+ 11968 11969
* 17 11859
* 419 11859
+ 11971 11972
= 11973 1
+ 11941 11969
+ 11944 11972
= 11976 11962
= 11972 1
+ 6287 1668
+ 6608 11900
= 11980 1
+ 5953 1668
+ 5972 11900
= 11983 5999
spec 6615 112 6616
refl 11982
law 11986
subst 11984 1668 6903 11985 11987
+ 1 11900
= 11980 11989
refl 11979
law 11991
subst 11990 6287 5953 6617 11992
subst 11981 11982 11942 11988 11993
* 419 8
+ 6608 6614
= 11995 11996
* 426 8
* 426 5
+ 11999 9344
= 11998 12000
all 12001
spec 74 244 1260
spec 12002 1 12003
spec 11997 112 12004
subst 11978 11979 11942 11994 12005
refl 11975
law 12007
subst 11977 11969 11942 12006 12008
+ 1 11972
= 11973 12010
= 11971 1
+ 59 6763
+ 69 6788
= 12014 9020
refl 12013
law 12016
subst 12015 59 64 8203 12017
spec 6139 1 6140
spec 72 112 12019
subst 12012 12013 11941 12018 12020
refl 11970
law 12022
subst 12011 11968 11941 12021 12023
subst 11974 11975 11943 12009 12024
* 11938 1
+ 70 6614
= 12026 12027
* 135 1
+ 485 59
= 12029 12030
all 12031
spec 80 5 1260
spec 12032 244 12033
spec 12028 3754 12034
subst 11940 11970 11943 12025 12035
subst 11940 11943 11931 11967 12036
* 11936 113
* 11938 3564
= 12039 12026
refl 12038
law 12041
subst 12040 113 3754 11495 12042
* 1 3564
= 11933 12044
spec 6233 5 6234
refl 11932
law 12047
subst 12045 651 11936 12046 12048
subst 11935 12038 11937 12043 12049
subst 11935 11937 11931 12037 12050
subst 11934 11932 11931 12051 12048
+ 5953 6763
+ 64 12053
+ 6903 12054
+ 5972 6788
+ 6787 12056
+ 11945 12057
= 12058 1
+ 6903 12053
+ 64 12060
+ 11945 12056
+ 6787 12062
= 12063 6806
= 12062 1
+ 6903 6763
+ 5953 12066
+ 11945 6788
+ 5972 12068
= 12069 5999
+ 11945 1
+ 1 11945
= 12071 12072
spec 15 6903 1260
spec 12073 6763 12074
refl 12067
law 12076
subst 12070 12066 11929 12075 12077
+ 11945 5999
+ 5972 12071
= 12079 12080
* 244 426
+ 12082 8
+ 12082 1
+ 5 12084
= 12083 12085
all 12086
spec 34 6903 1260
spec 12087 5953 12088
spec 12081 6763 12089
subst 12065 12067 11930 12078 12090
refl 12061
law 12092
subst 12064 12060 11930 12091 12093
+ 11945 6806
+ 6787 12071
= 12095 12096
spec 12087 64 12088
spec 12097 12053 12098
subst 12059 12061 11931 12094 12099
* 651 1
+ 6763 12101
+ 6903 12102
+ 11945 11919
= 12104 12071
= 11919 1
+ 64 5953
+ 6763 12107
+ 6787 5972
+ 6788 12109
= 12110 1
+ 6763 5953
+ 64 12112
+ 6788 5972
+ 6787 12114
= 12115 6806
spec 9021 5953 9022
refl 12113
law 12118
subst 12116 12112 12053 12117 12119
+ 6788 6806
= 12121 11963
spec 9200 64 9201
spec 12122 5953 12123
subst 12111 12113 12054 12120 12124
= 11919 8143
= 11918 1
* 11936 1
* 11938 5
= 12129 1
+ 59 6287
+ 69 6608
= 12132 1
+ 64 6287
+ 6787 6608
= 12135 6806
refl 12134
law 12137
subst 12136 6287 5953 6617 12138
= 12132 6621
refl 12131
law 12141
subst 12140 59 64 8203 12142
subst 12133 12134 12107 12139 12143
spec 12028 1 12034
subst 12130 12131 12107 12144 12145
= 11918 64
refl 12101
law 12148
subst 12147 651 11936 12046 12149
subst 12127 12128 12107 12146 12150
refl 12102
law 12152
subst 12126 12101 12107 12151 12153
subst 12106 12108 12054 12125 12154
refl 12103
law 12156
subst 12105 12102 12054 12155 12157
+ 1 11919
= 11920 12159
+ 1668 12102
refl 12161
law 12162
subst 12160 1668 6903 11985 12163
subst 11928 12103 12055 12158 12164
subst 11928 12055 11931 12100 12165
subst 11928 11931 11932 12052 12166
subst 11922 113 17 11927 12167
subst 11912 651 127 11917 12168
mp 11908 11909 12169
intro 12170
mp 11905 1260 12171
intro 12172
gen 12173
mp 116 1260 12174
intro 12175
dne 12176
mp 11899 1260 12177
intro 12178
gen 12179
mp 131 1260 12180
intro 12181
dne 12182
intro 12183
intro 12184
gen 12185
gen 12186
gen 12187
gen 12188
mp 158 11894 12189
intro 12190
+ 244 112
+ 12192 1
= 12193 133
imp 12194 89
all 12195
imp 12196 89
+ 419 127
+ 12198 1
= 12199 12192
imp 12200 89
all 12201
imp 12202 89
+ 12192 8
= 12204 133
spec 12201 8 1260
+ 12198 18
= 12207 3754
+ 5910 1
= 12207 12209
= 12207 1
+ 112 244
+ 5 12212
+ 1 12213
+ 651 113
+ 5910 3564
= 1 12216
= 12216 1
+ 11936 3754
+ 11938 11859
= 12220 1
+ 1 12212
+ 5 12222
spec 32 12212 6397
+ 244 3754
+ 5 12225
+ 419 11859
+ 17 12227
= 12228 25
= 12227 1
+ 1 12192
+ 5 12198
= 12232 8
spec 6233 112 6234
refl 12231
law 12235
subst 12233 12192 12212 12234 12236
+ 419 8
+ 5 3471
= 12238 12239
+ 426 8
+ 5 3486
= 12241 12242
all 12243
spec 34 244 1260
spec 12244 1 12245
spec 12240 112 12246
subst 12230 12231 12222 12237 12247
refl 12226
law 12249
subst 12229 12225 12222 12248 12250
+ 11938 1
+ 17 3471
= 12252 12253
spec 6029 244 6030
spec 12254 3754 12255
subst 12221 12226 12223 12251 12256
subst 12221 12223 12214 12224 12257
+ 11936 113
+ 11938 3564
= 12260 12252
refl 12259
law 12262
subst 12261 113 3754 11495 12263
+ 1 3564
= 12216 12265
refl 12215
law 12267
subst 12266 651 11936 12046 12268
subst 12218 12259 12219 12264 12269
subst 12218 12219 12214 12258 12270
subst 12217 12215 12214 12271 12268
+ 12212 13
+ 127 419
+ 12274 289
= 12275 1
+ 1 11936
+ 112 12277
+ 5 11938
+ 127 12279
= 12280 1
+ 112 11936
+ 1 12282
+ 127 11938
+ 5 12284
= 12285 8
+ 127 25
= 12287 11845
spec 6540 5 6541
spec 12288 244 12289
refl 12283
law 12291
subst 12286 12282 12213 12290 12292
spec 6550 11936 6551
subst 12281 12283 12214 12293 12294
+ 244 13
+ 112 12296
+ 419 289
+ 127 12298
= 12299 128
= 12298 1
+ 1 651
+ 5 5910
= 12303 8
refl 12302
law 12305
subst 12304 651 11936 12046 12306
spec 12240 5 12246
subst 12301 12302 12277 12307 12308
refl 12297
law 12310
subst 12300 12296 12277 12309 12311
+ 12274 1
+ 127 3471
= 12313 12314
+ 651 1
= 12316 6537
all 12317
spec 23 112 1260
spec 12318 244 12319
spec 12315 13 12320
subst 12276 12297 12278 12312 12321
subst 12276 12278 12214 12295 12322
+ 12212 8
+ 12274 18
= 12325 12313
refl 12324
law 12327
subst 12326 8 13 6339 12328
+ 1 18
= 12207 12330
refl 12204
law 12332
subst 12331 12192 12212 12234 12333
subst 12211 12324 12273 12329 12334
subst 12211 12273 12214 12323 12335
subst 12211 12214 12215 12272 12336
subst 12210 113 17 11927 12337
subst 12208 651 127 11917 12338
mp 12205 12206 12339
intro 12340
mp 12203 1260 12341
intro 12342
gen 12343
mp 116 1260 12344
intro 12345
dne 12346
mp 12197 1260 12347
intro 12348
gen 12349
mp 131 1260 12350
intro 12351
dne 12352
intro 12353
intro 12354
gen 12355
gen 12356
gen 12357
gen 12358
mp 145 12191 12359
intro 12360
= 6548 17
spec 10581 8 1260
+ 244 18
= 12364 1
= 12364 13
= 1 3405
subst 12367 3564 112 1260 3571
refl 112
law 12369
subst 7955 112 3564 12368 12370
+ 1 11859
+ 3405 5
= 1 12373
= 12373 1
+ 3751 5
= 12376 1
+ 5 4881
spec 32 127 6397
+ 17 651
= 12380 25
spec 6304 1 6305
refl 6549
law 12383
subst 12381 128 4881 12382 12384
+ 3751 1
+ 17 3459
= 12386 12387
spec 6029 127 6030
spec 12388 1 12389
subst 12377 6549 12378 12385 12390
subst 12377 12378 12372 12379 12391
= 12373 13
spec 6304 5 6305
refl 6855
law 12395
subst 12393 3564 11859 12394 12396
subst 12375 11868 12372 12392 12397
subst 12374 6855 12372 12398 12396
+ 127 13
+ 244 289
= 12401 1
+ 5 3405
= 12403 8
refl 12265
law 12405
subst 12404 3564 11859 12394 12406
all 12240
spec 34 127 1260
spec 12408 1 12409
spec 6539 5 12410
subst 12402 12265 12372 12407 12411
= 12364 3459
refl 6548
law 12414
subst 12413 8 13 6339 12415
subst 12365 12400 12372 12412 12416
subst 12365 12372 6855 12399 12417
subst 12366 3564 112 12371 12418
subst 12365 113 17 11927 12419
mp 12362 12363 12420
intro 12421
mp 10583 1260 12422
intro 12423
gen 12424
mp 116 1260 12425
intro 12426
dne 12427
mp 5595 1260 12428
intro 12429
gen 12430
mp 116 1260 12431
intro 12432
dne 12433
intro 12434
intro 12435
gen 12436
gen 12437
gen 12438
mp 126 12361 12439
intro 12440
= 8728 1
spec 106 0 1260
= 8730 1
subst 12444 5 1 1260 8734
mp 12442 12443 12445
intro 12446
intro 12447
gen 12448
gen 12449
mp 111 12441 12450
intro 12451
= 8755 193
spec 100 51 1260
= 1 6
subst 12455 193 353 8774 11655
subst 8759 353 193 12456 8757
mp 12453 12454 12457
intro 12458
gen 12459
mp 103 12452 12460
intro 12461
spec 95 1 1260
spec 3 1 1260
mp 3 12463 12464
intro 12465
gen 12466
mp 98 12462 12467
intro 12468
= 8760 1
spec 90 0 1260
mp 12470 12471 8764
intro 12472
gen 12473
mp 93 12469 12474
intro 12475
* 69 193
* 5 193
* 17 12478
= 12477 12479
imp 84 12480
all 12481
* 59 0
* 1 0
* 5 12484
= 12483 12485
ind 84
* 69 0
= 12488 1
* 5 0
* 17 0
= 12491 70
= 1 12490
mul0 1
law 12494
refl 12484
law 12496
subst 12493 12484 0 12495 12497
refl 12490
law 12499
subst 12492 0 12484 12498 12500
= 1 12491
mul0 5
law 12503
subst 12502 12490 0 12504 12500
subst 10291 12490 12485 12501 12505
mul0 59
law 12507
subst 12489 0 12485 12506 12508
mp 12486 12487 12509
* 541 6
= 12511 1
+ 82 69
* 541 5
+ 12514 541
= 12515 1
+ 83 69
+ 9450 541
= 12518 1
+ 59 5
* 17 12520
+ 69 17
* 112 12522
= 12523 485
* 17 6
= 1 12525
mulS 5 1
law 12527
refl 12478
law 12529
subst 12526 12478 12520 12528 12530
refl 12521
law 12532
subst 12524 12520 12478 12531 12533
= 1 12523
+ 69 1
* 112 12536
+ 9450 485
= 12537 12538
spec 6991 59 6992
spec 12539 5 12540
subst 12535 12521 12517 12541 12533
subst 12519 12521 12479 12534 12542
= 12515 8508
refl 12513
law 12545
subst 12544 82 83 1260 12546
subst 12516 12517 12479 12543 12547
mulS 69 1
law 12549
subst 12512 12513 12479 12548 12550
intro 12551
gen 12552
mp 12482 12510 12553
gen 12554
gen 12555
mp 87 12476 12556
intro 12557
+ 112 17
* 12559 5
= 12560 1
* 1 18
* 5 12559
= 12563 1
+ 8111 64
+ 6763 6787
= 12566 1
+ 70 64
+ 148 6787
+ 148 1
= 12569 12570
spec 66 1 1260
spec 65 5 12572
refl 12568
law 12574
subst 12571 64 59 12573 12575
+ 1 6787
= 12566 12577
spec 65 17 12572
refl 12565
law 12580
subst 12578 8111 70 12579 12581
subst 12567 12568 77 12576 12582
* 5 113
+ 6763 59
= 12584 12585
spec 73 17 6176
spec 12586 5 12587
subst 12564 12565 77 12583 12588
* 12559 1
* 1 12559
= 12590 12591
spec 66 18 1260
spec 12592 1 12593
subst 12561 12562 77 12589 12594
gen 12595
gen 12596
gen 12597
mp 81 12558 12598
intro 12599
* 17 11679
* 17 193
+ 69 12602
= 12601 12603
imp 72 12604
all 12605
* 5 8760
+ 59 12490
= 12607 12608
ind 72
* 17 8728
= 12611 1
= 69 1
+ 59 0
+ 69 0
= 12615 12536
refl 12614
law 12617
subst 12616 0 12490 12505 12618
= 1 12615
add0 59
law 12621
subst 12620 12614 59 12622 12618
subst 12613 12614 12608 12619 12623
= 12611 70
refl 12607
law 12626
subst 12625 8760 1 8764 12627
subst 12612 59 12608 12624 12628
mp 12609 12610 12629
* 112 11693
= 12631 1
* 17 9
s 18
* 112 12634
= 12635 1
+ 68 17
* 112 18
+ 12638 112
= 12639 1
+ 71 17
+ 541 148
+ 12642 112
= 12643 1
+ 70 17
+ 69 12645
+ 148 112
+ 541 12647
+ 541 1
= 12648 12649
* 112 6
= 1 12651
mulS 17 1
law 12653
refl 12602
law 12655
subst 12652 12602 12645 12654 12656
refl 12646
law 12658
subst 12650 12645 12602 12657 12659
+ 12642 1
+ 541 12570
= 12661 12662
+ 1019 5
+ 12664 1
+ 1019 8
= 12665 12666
all 12667
spec 23 69 1260
spec 12668 70 12669
spec 12663 17 12670
subst 12644 12646 12603 12660 12671
= 12639 3754
refl 12637
law 12674
subst 12673 68 71 1260 12675
subst 12640 12641 12603 12672 12676
mulS 17 8
law 12678
subst 12636 12637 12603 12677 12679
= 12631 485
addS 5 1
law 12682
refl 12601
law 12684
subst 12681 11679 9 12683 12685
subst 12632 12633 12603 12680 12686
intro 12687
gen 12688
mp 12606 12630 12689
gen 12690
gen 12691
mp 75 12600 12692
intro 12693
= 12478 10953
imp 65 12695
all 12696
= 12484 48
ind 65
= 12490 1
* 0 5
= 1 12701
spec 49 1 1260
refl 48
law 12704
subst 12702 48 0 12703 12705
subst 12700 0 48 12706 12495
mp 12698 12699 12707
= 12525 1
= 12522 1
+ 64 5
* 6 17
= 1 12712
spec 62 1 1260
spec 61 5 12714
refl 10953
law 12716
subst 12713 10953 12711 12715 12717
= 12522 42
refl 12520
law 12720
subst 12719 59 64 1260 12721
subst 12710 12711 10953 12718 12722
subst 12709 12520 10953 12723 12528
intro 12724
gen 12725
mp 12697 12708 12726
gen 12727
mp 67 12694 12728
intro 12729
* 6 193
+ 12478 193
= 12731 12732
imp 61 12733
all 12734
+ 12484 0
= 11069 12736
ind 61
= 11073 1
+ 12490 0
= 1 12740
add0 12484
law 12742
refl 12736
law 12744
subst 12741 12736 12484 12743 12745
subst 10291 12484 12736 12746 12498
subst 12739 0 12736 12747 11077
mp 12737 12738 12748
* 168 6
= 12750 1
+ 8985 168
= 12752 1
+ 60 6
+ 69 5
+ 12755 168
= 12756 1
+ 60 5
s 12758
+ 12755 17
s 12760
= 12761 1
+ 12520 1
s 12763
+ 12522 5
s 12765
= 12766 1
+ 12520 193
+ 12522 6
= 12769 11681
refl 12768
law 12771
subst 12770 12520 12478 12531 12772
= 1 12769
addS 12520 1
law 12775
subst 12774 12768 12764 12776 12772
subst 12767 12768 12732 12773 12777
= 12761 193
+ 12755 1
+ 12536 5
= 12780 12781
+ 634 1
+ 12649 5
= 12783 12784
all 12785
spec 29 59 1260
spec 12786 1 12787
spec 12782 5 12788
refl 12759
law 12790
subst 12779 12758 12763 12789 12791
subst 12762 12764 12732 12778 12792
addS 60 5
law 12794
subst 12757 12759 12732 12793 12795
= 12752 11685
subst 12797 58 60 1260 11196
subst 12753 12754 12732 12796 12798
mulS 6 1
law 12800
subst 12751 11194 12732 12799 12801
intro 12802
gen 12803
mp 12735 12749 12804
gen 12805
mp 63 12730 12806
intro 12807
* 51 193
= 12809 193
imp 56 12810
all 12811
* 51 0
= 12813 0
ind 56
mul0 51
law 12816
mp 12814 12815 12817
* 51 6
= 12819 1
+ 55 51
+ 218 51
= 12822 1
+ 55 0
s 12824
+ 218 0
s 12826
= 12827 1
s 55
= 219 193
refl 12829
law 12831
subst 12830 55 1 1260 12832
= 12827 193
add0 55
law 12835
refl 12825
law 12837
subst 12834 12824 55 12836 12838
subst 12828 12829 193 12833 12839
addS 55 0
law 12841
subst 12823 12825 193 12840 12842
mulS 51 1
law 12844
subst 12820 12821 193 12843 12845
intro 12846
gen 12847
mp 12812 12818 12848
mp 57 12808 12849
intro 12850
= 6122 1
+ 12484 1
+ 12490 5
= 12854 1
= 12854 13
refl 12853
law 12857
subst 12856 12484 0 12495 12858
subst 12855 2 1 12464 12859
mulS 1 0
law 12861
subst 12852 12853 1 12860 12862
gen 12863
mp 54 12851 12864
intro 12865
* 0 193
= 12867 0
imp 49 12868
all 12869
* 0 0
= 12871 0
ind 49
mul0 0
law 12874
mp 12872 12873 12875
* 0 6
= 12877 1
+ 48 0
+ 12701 0
= 12880 1
add0 48
law 12882
subst 12881 48 0 1260 12883
mulS 0 1
law 12885
subst 12878 12879 0 12884 12886
intro 12887
gen 12888
mp 12870 12876 12889
mp 50 12866 12890
intro 12891
= 113 25
imp 12893 4878
= 128 8
= 127 5
imp 12895 12896
all 12897
spec 40 17 1260
spec 12898 5 12899
spec 12894 1 12900
= 11741 1
spec 14 5 8756
subst 12902 13 8 12903 1260
subst 10836 42 8 12904 11777
mp 36 12901 12905
intro 12906
gen 12907
gen 12908
gen 12909
mp 47 12892 12910
intro 12911
+ 17 193
= 12913 11679
imp 12914 37
imp 38 12915
all 12916
= 8728 8760
imp 12918 104
ind 38
subst 12444 8760 1 8764 1260
subst 4419 8728 1 12921 11698
intro 12922
mp 12919 12920 12923
= 11736 9
inj 25 8
law 12926
+ 112 6
= 12928 1
subst 12929 11679 9 12683 1260
= 1 12928
addS 17 1
law 12932
refl 12913
law 12934
subst 12931 12913 11736 12933 12935
subst 11739 12913 9 12930 12936
mp 12925 12927 12937
mp 36 1260 12938
intro 12939
intro 12940
gen 12941
mp 12917 12924 12942
gen 12943
gen 12944
mp 41 12912 12945
intro 12946
+ 112 18
= 12948 1
+ 12559 5
= 12950 1
+ 289 1
+ 17 112
+ 12953 1
= 12954 6833
spec 6029 17 6030
spec 12955 1 12956
= 12950 13
spec 3755 5 3756
refl 19
law 12960
subst 12958 18 289 12959 12961
subst 12951 12952 31 12957 12962
= 1 12950
+ 12559 1
= 12965 6832
spec 6857 5 6858
spec 12966 1 12967
subst 12964 19 20 12968 12961
subst 12949 19 31 12963 12969
gen 12970
gen 12971
gen 12972
mp 35 12947 12973
intro 12974
+ 17 13
+ 135 17
= 1 12977
spec 6857 1 6858
spec 6028 5 12979
refl 26
law 12981
subst 12978 26 12976 12980 12982
= 12948 113
refl 20
law 12985
subst 12984 8 13 6339 12986
subst 12949 12976 26 12983 12987
subst 12951 20 26 12988 12968
gen 12989
gen 12990
gen 12991
mp 30 12975 12992
intro 12993
+ 18 193
+ 17 11679
= 12995 12996
imp 21 12997
all 12998
+ 8 0
+ 5 8760
= 13000 13001
ind 21
+ 18 0
= 13004 1
= 18 25
= 1 8728
refl 8760
law 13008
subst 13007 8760 1 8764 13009
refl 8
law 13011
subst 13006 1 8760 13010 13012
add0 8
law 13014
subst 13005 8 13001 13013 13015
mp 13002 13003 13016
+ 12559 6
= 13018 1
s 19
s 12950
= 13021 1
s 20
s 12948
= 13024 1
+ 17 9
+ 112 12634
= 13027 113
= 1 11693
subst 13029 11679 9 12683 11709
refl 13026
law 13031
subst 13028 9 11679 13030 13032
= 1 13027
addS 17 8
law 13035
subst 13034 13026 13023 13036 13032
subst 13025 13026 12996 13033 13037
= 13021 193
refl 13020
law 13040
subst 13039 19 20 1260 13041
subst 13022 13023 12996 13038 13042
addS 18 1
law 13044
subst 13019 13020 12996 13043 13045
intro 13046
gen 13047
mp 12999 13017 13048
gen 13049
gen 13050
mp 24 12994 13051
intro 13052
= 11679 8698
imp 14 13054
all 13055
= 8760 2
ind 14
+ 0 5
= 1 13059
refl 2
law 13061
subst 13060 2 1 12464 13062
subst 12442 1 2 13063 8764
mp 13057 13058 13064
= 12634 1
s 13
= 1 8701
spec 11 1 1260
spec 10 5 13069
subst 13068 8698 13067 13070 8776
= 12634 193
refl 9
law 13073
subst 13072 8 13 1260 13074
subst 13066 13067 8698 13071 13075
subst 11694 9 8698 13076 12683
intro 13077
gen 13078
mp 13056 13065 13079
gen 13080
mp 16 13053 13081
intro 13082
+ 6 193
s 11679
= 13084 13085
imp 10 13086
all 13087
+ 193 0
= 13089 8761
ind 10
+ 6 0
= 13092 1
subst 11630 1 8760 13010 11655
add0 193
law 13095
subst 13093 193 8761 13094 13096
mp 13090 13091 13097
+ 168 6
= 13099 1
s 7
s 8704
= 13102 1
s 9
s 12634
= 13105 193
refl 13104
law 13107
subst 13106 9 11679 13030 13108
= 13102 193
refl 13101
law 13111
subst 13110 7 9 1260 13112
subst 13103 13104 13085 13109 13113
addS 6 1
law 13115
subst 13100 13101 13085 13114 13116
intro 13117
gen 13118
mp 13088 13098 13119
gen 13120
mp 12 13083 13121
intro 13122
+ 0 193
= 13124 193
imp 3 13125
all 13126
+ 0 0
= 13128 0
ind 3
add0 0
law 13131
mp 13129 13130 13132
+ 0 6
= 13134 1
s 2
s 13059
= 13137 193
refl 13136
law 13139
subst 13138 2 1 1260 13140
addS 0 1
law 13142
subst 13135 13136 193 13141 13143
intro 13144
gen 13145
mp 13127 13133 13146
mp 4 13123 13147"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 8
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 8 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)) → False)) → False) → False)) → False) → (((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n2) * n1))) + n11)))) ∧ ((((n10 + n9) = n11) → False) → ((n11 + n9) = n10)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n9)))))))))))))))))))) :=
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
