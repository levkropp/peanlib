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
* 67 5
s 68
= 25 69
imp 70 9
all 71
imp 72 9
* 3 69
+ 74 23
= 13 75
imp 76 9
all 77
imp 78 9
imp 79 9
imp 73 80
imp 81 9
v n6
= 44 83
imp 84 9
all 85
imp 86 9
v n15
* 67 88
s 89
= 51 90
imp 91 9
all 92
imp 93 9
v n16
* 3 90
+ 96 13
= 95 97
imp 98 9
all 99
imp 100 9
imp 101 9
imp 94 102
imp 103 9
v n10
s 105
* 106 88
s 107
= 44 108
imp 109 9
all 110
imp 111 9
* 3 108
+ 113 5
= 95 114
imp 115 9
all 116
imp 117 9
imp 118 9
imp 112 119
imp 120 9
+ 5 13
= 122 3
imp 123 9
+ 3 13
= 125 5
imp 124 126
imp 127 9
imp 121 128
imp 129 9
imp 130 9
imp 104 131
imp 132 9
imp 133 9
all 134
imp 135 9
imp 136 9
all 137
imp 138 9
* 13 5
s 140
+ 141 3
s 24
* 143 26
s 144
= 142 145
imp 146 9
all 147
imp 148 9
* 3 145
+ 150 140
= 45 151
imp 152 9
all 153
imp 154 9
imp 155 9
imp 149 156
imp 157 9
imp 158 9
imp 139 159
imp 160 9
imp 161 9
imp 66 162
imp 163 9
imp 164 9
all 165
imp 166 9
imp 167 9
all 168
imp 169 9
imp 87 170
all 171
imp 172 9
imp 82 173
imp 174 9
imp 175 9
imp 22 176
imp 177 9
imp 178 9
all 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 159
imp 185 9
imp 186 9
imp 66 187
imp 188 9
imp 189 9
all 190
imp 191 9
imp 192 9
all 193
imp 194 9
imp 49 195
all 196
imp 197 9
imp 42 198
imp 199 9
imp 200 9
imp 22 201
imp 202 9
imp 203 9
all 204
imp 205 9
imp 206 9
all 207
imp 208 9
= 3 0
imp 210 9
= 51 5
imp 212 9
all 213
imp 214 9
= 44 26
imp 216 9
all 217
imp 218 9
v n7
* 27 220
s 221
= 51 222
imp 223 9
all 224
imp 225 9
v n8
* 3 222
+ 228 13
= 227 229
imp 230 9
all 231
imp 232 9
imp 233 9
imp 226 234
imp 235 9
* 24 220
s 237
= 44 238
imp 239 9
all 240
imp 241 9
* 3 238
+ 243 5
= 227 244
imp 245 9
all 246
imp 247 9
imp 248 9
imp 242 249
imp 250 9
+ 5 0
= 252 3
imp 253 9
+ 3 0
= 255 5
imp 254 256
imp 257 9
imp 251 258
imp 259 9
imp 260 9
imp 236 261
imp 262 9
imp 263 9
all 264
imp 265 9
imp 266 9
all 267
imp 268 9
imp 269 9
imp 219 270
imp 215 271
all 272
all 273
imp 211 274
imp 209 275
all 276
all 277
all 278
all 279"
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
all 1137
all 1138
all 1139
all 1140
= 837 219
imp 1142 89
all 1143
imp 1144 89
+ 224 112
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
* 254 262
s 1154
= 169 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 17
= 924 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
s 255
* 1169 262
s 1170
= 7 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 5
= 924 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 1184 294
imp 1185 89
imp 1186 89
imp 1168 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 324
imp 1196 89
imp 1197 89
imp 253 1198
imp 1199 89
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 236 1206
all 1207
imp 1208 89
imp 1153 1209
imp 1210 89
imp 1211 89
imp 232 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
= 1 51
imp 1220 1221
all 1222
all 1223
all 1224
all 1225
s 418
* 1227 5
s 1228
= 837 1229
imp 1230 89
all 1231
imp 1232 89
* 1 1229
+ 1234 112
= 17 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
imp 1233 1240
imp 1241 89
= 7 254
imp 1243 89
all 1244
imp 1245 89
imp 1246 1120
all 1247
imp 1248 89
imp 1242 1249
imp 1250 89
imp 1251 89
imp 232 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
* 992 5
s 1261
= 735 1262
imp 1263 89
all 1264
imp 1265 89
* 1 1262
+ 1267 127
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1266 1273
imp 1274 89
= 7 426
imp 1276 89
all 1277
imp 1278 89
* 254 914
s 1280
= 169 1281
imp 1282 89
all 1283
imp 1284 89
v n14
* 1 1281
+ 1287 17
= 1286 1288
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
imp 1285 1293
imp 1294 89
s 907
* 1296 914
s 1297
= 7 1298
imp 1299 89
all 1300
imp 1301 89
* 1 1298
+ 1303 5
= 1286 1304
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
imp 1302 1309
imp 1310 89
imp 1311 294
imp 1312 89
imp 1313 89
imp 1295 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 324
imp 1323 89
imp 1324 89
imp 253 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1279 1333
all 1334
imp 1335 89
imp 1275 1336
imp 1337 89
imp 1338 89
imp 232 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
* 992 272
s 1348
= 169 1349
imp 1350 89
all 1351
imp 1352 89
* 1 1349
+ 1354 17
= 255 1355
imp 1356 89
all 1357
imp 1358 89
imp 1359 89
imp 1353 1360
imp 1361 89
s 426
* 1363 272
s 1364
= 7 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 5
= 255 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
imp 1378 294
imp 1379 89
imp 1380 89
imp 1362 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
= 17 59
imp 1390 89
imp 1389 1391
imp 1392 89
imp 1393 89
imp 1347 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1260 1402
all 1403
all 1404
all 1405
all 1406
all 1407
= 59 0
imp 1409 89
= 5 0
imp 1411 89
imp 1410 1412
all 1413
all 1414
imp 1410 192
all 1416
all 1417
= 135 17
imp 1419 89
= 18 112
imp 1420 1421
imp 115 564
imp 1423 104
imp 1422 1424
all 1425
all 1426
all 1427
all 1428
+ 5 112
= 1430 1
imp 1431 89
+ 1 112
= 1433 5
imp 1432 1434
imp 1435 89
imp 1007 1436
imp 1437 89
imp 1438 89
imp 991 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1018 104
imp 1447 1448
all 1449
all 1450
all 1451
all 1452
all 1453
all 1454
imp 192 1410
imp 1412 1456
all 1457
all 1458
* 237 426
s 1460
= 169 1461
imp 1462 89
all 1463
imp 1464 89
* 1 1461
+ 1466 17
= 272 1467
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
imp 1465 1472
imp 1473 89
+ 5 0
= 1475 1
imp 1476 89
+ 1 0
= 1478 5
imp 1477 1479
imp 1480 89
imp 1007 1481
imp 1482 89
imp 1483 89
imp 1474 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 614 1493
all 1494
imp 192 1495
imp 1495 192
imp 1497 89
imp 1496 1498
imp 1499 89
imp 1134 1500
all 1501
all 1502
all 1503
all 1504
all 1505
= 837 889
imp 1507 89
all 1508
imp 1509 89
+ 894 112
= 17 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1510 1516
imp 1517 89
* 254 1286
s 1519
= 169 1520
imp 1521 89
all 1522
imp 1523 89
v n15
* 1 1520
+ 1526 17
= 1525 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1524 1532
imp 1533 89
* 1083 1286
s 1535
= 7 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 5
= 1525 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 294
imp 1550 89
imp 1551 89
imp 1534 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 324
imp 1561 89
imp 1562 89
imp 253 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 906 1571
all 1572
imp 1573 89
imp 1518 1574
imp 1575 89
imp 1576 89
imp 232 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 324
imp 1586 89
imp 1587 89
imp 253 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 236 1596
all 1597
imp 1598 89
imp 1153 1599
imp 1600 89
imp 1601 89
imp 232 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 1221
all 1611
all 1612
all 1613
* 254 1525
s 1615
= 169 1616
imp 1617 89
all 1618
imp 1619 89
v n16
* 1 1616
+ 1622 17
= 1621 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1620 1628
imp 1629 89
* 1083 1525
s 1631
= 7 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 5
= 1621 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 294
imp 1646 89
imp 1647 89
imp 1630 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 324
imp 1657 89
imp 1658 89
imp 253 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 906 1667
all 1668
imp 1669 89
imp 1518 1670
imp 1671 89
imp 1672 89
imp 232 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 324
imp 1682 89
imp 1683 89
imp 253 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1246 1692
all 1693
imp 1694 89
imp 1242 1695
imp 1696 89
imp 1697 89
imp 232 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
v n17
* 254 1707
s 1708
= 169 1709
imp 1710 89
all 1711
imp 1712 89
v n18
* 1 1709
+ 1715 17
= 1714 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1713 1721
imp 1722 89
* 1083 1707
s 1724
= 7 1725
imp 1726 89
all 1727
imp 1728 89
* 1 1725
+ 1730 5
= 1714 1731
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
imp 1729 1736
imp 1737 89
imp 1738 294
imp 1739 89
imp 1740 89
imp 1723 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 324
imp 1750 89
imp 1751 89
imp 253 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 906 1760
all 1761
imp 1762 89
imp 1518 1763
imp 1764 89
imp 1765 89
imp 232 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 324
imp 1775 89
imp 1776 89
imp 253 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1279 1785
all 1786
imp 1787 89
imp 1275 1788
imp 1789 89
imp 1790 89
imp 232 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
= 837 1262
imp 1800 89
all 1801
imp 1802 89
+ 1267 112
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1803 1809
imp 1810 89
imp 1279 962
all 1812
imp 1813 89
imp 1811 1814
imp 1815 89
imp 1816 89
imp 232 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 1391
imp 1826 89
imp 1827 89
imp 1799 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1706 1836
all 1837
all 1838
all 1839
all 1840
imp 1518 965
imp 1842 89
imp 1843 89
imp 232 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 104
imp 976 1853
all 1854
all 1855
all 1856
all 1857
all 1858
all 1859
imp 1067 1692
all 1861
imp 1862 89
imp 851 1863
imp 1864 89
imp 1865 89
imp 232 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
* 237 5
s 1875
= 353 1876
imp 1877 89
all 1878
imp 1879 89
* 1 1876
+ 1881 0
= 17 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
imp 1880 1887
imp 1888 89
= 7 127
imp 1890 89
all 1891
imp 1892 89
* 273 924
s 1894
= 7 1895
imp 1896 89
all 1897
imp 1898 89
* 1 1895
+ 1900 5
= 907 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
imp 1899 1906
imp 1907 89
imp 1908 294
imp 1909 89
imp 1910 89
imp 1082 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 324
imp 1920 89
imp 1921 89
imp 253 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1893 1930
all 1931
imp 1932 89
imp 1889 1933
imp 1934 89
imp 1935 89
imp 232 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 614 1945
all 1946
imp 192 1947
imp 1947 192
imp 1949 89
imp 1948 1950
imp 1951 89
imp 1874 1952
all 1953
all 1954
all 1955
all 1956
* 1169 914
s 1958
= 7 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 5
= 1286 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
imp 1972 294
imp 1973 89
imp 1974 89
imp 1295 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 324
imp 1984 89
imp 1985 89
imp 253 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1067 1994
all 1995
imp 1996 89
imp 851 1997
imp 1998 89
imp 1999 89
imp 232 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 1067 1571
all 2011
imp 2012 89
imp 851 2013
imp 2014 89
imp 2015 89
imp 232 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 1067 1667
all 2028
imp 2029 89
imp 851 2030
imp 2031 89
imp 2032 89
imp 232 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
all 2044
= 1707 1075
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 1073 2050
imp 2051 89
= 1707 1091
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 1089 2057
imp 2058 89
imp 2059 294
imp 2060 89
imp 2061 89
imp 2052 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 324
imp 2071 89
imp 2072 89
imp 253 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 1067 2081
all 2082
imp 2083 89
imp 851 2084
imp 2085 89
imp 2086 89
imp 232 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
all 2098
all 2099
hyp
spec 1140 244 2101
spec 2100 127 2102
spec 2045 1 2103
spec 2027 1 2104
* 254 272
s 2106
= 169 2107
imp 2108 89
all 2109
imp 2110 89
* 1 2107
+ 2112 17
= 255 2113
imp 2114 89
all 2115
imp 2116 89
imp 2117 89
imp 2111 2118
imp 2119 89
* 418 272
s 2121
= 7 2122
imp 2123 89
all 2124
imp 2125 89
* 1 2122
+ 2127 5
= 255 2128
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
imp 2126 2133
imp 2134 89
imp 2135 1481
imp 2136 89
imp 2137 89
imp 2120 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
= 837 17
imp 2148 89
all 2149
imp 2150 89
* 237 255
s 2152
= 169 2153
imp 2154 89
all 2155
imp 2156 89
* 1 2153
+ 2158 17
= 262 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2157 2164
imp 2165 89
= 7 257
imp 2167 89
all 2168
imp 2169 89
+ 263 5
= 262 2171
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
imp 2170 2176
imp 2177 89
imp 2178 1481
imp 2179 89
imp 2180 89
imp 2166 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 614 2190
all 2191
imp 192 2192
imp 2192 192
imp 2194 89
imp 2193 2195
* 237 262
s 2197
= 169 2198
imp 2199 89
all 2200
imp 2201 89
* 1 2198
+ 2203 17
= 924 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2202 2209
imp 2210 89
* 992 262
s 2212
= 7 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 5
= 924 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 1481
imp 2227 89
imp 2228 89
imp 2211 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 1893 2238
all 2239
imp 192 2240
imp 2240 192
imp 2242 89
imp 2241 2243
imp 2244 89
imp 1585 2245
* 925 1525
s 2247
= 7 2248
imp 2249 89
all 2250
imp 2251 89
* 1 2248
+ 2253 5
= 1621 2254
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
imp 2252 2259
imp 2260 89
imp 2261 294
imp 2262 89
imp 2263 89
imp 1630 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 324
imp 2273 89
imp 2274 89
imp 253 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 1067 2283
all 2284
imp 2285 89
imp 851 2286
imp 2287 89
imp 2288 89
imp 232 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
* 237 924
s 2298
= 169 2299
imp 2300 89
all 2301
imp 2302 89
* 1 2299
+ 2304 17
= 907 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 2303 2310
imp 2311 89
* 1363 924
s 2313
= 7 2314
imp 2315 89
all 2316
imp 2317 89
* 1 2314
+ 2319 5
= 907 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2318 2325
imp 2326 89
imp 2327 1481
imp 2328 89
imp 2329 89
imp 2312 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 614 2339
all 2340
imp 192 2341
imp 2341 192
imp 2343 89
imp 2342 2344
imp 2345 89
imp 2297 2346
all 2347
* 254 1621
s 2349
= 169 2350
imp 2351 89
all 2352
imp 2353 89
* 1 2350
+ 2355 17
= 1707 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2354 2361
imp 2362 89
* 1083 1621
s 2364
= 7 2365
imp 2366 89
all 2367
imp 2368 89
* 1 2365
+ 2370 5
= 1707 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2369 2376
imp 2377 89
imp 2378 294
imp 2379 89
imp 2380 89
imp 2363 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 324
imp 2390 89
imp 2391 89
imp 253 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 1067 2400
all 2401
imp 2402 89
imp 851 2403
imp 2404 89
imp 2405 89
imp 232 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
* 237 907
s 2415
= 169 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 17
= 914 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
* 992 907
s 2430
= 7 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 5
= 914 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 1481
imp 2445 89
imp 2446 89
imp 2429 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 614 2456
all 2457
imp 192 2458
imp 2458 192
imp 2460 89
imp 2459 2461
imp 2462 89
imp 2414 2463
all 2464
all 2465
= 1714 1075
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 1073 2471
imp 2472 89
= 1714 1091
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
imp 1089 2478
imp 2479 89
imp 2480 294
imp 2481 89
imp 2482 89
imp 2473 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 324
imp 2492 89
imp 2493 89
imp 253 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 1067 2502
all 2503
imp 2504 89
imp 851 2505
imp 2506 89
imp 2507 89
imp 232 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
= 1286 1467
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 1465 2521
imp 2522 89
= 1286 1000
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 998 2528
imp 2529 89
imp 2530 1481
imp 2531 89
imp 2532 89
imp 2523 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 614 2542
all 2543
imp 192 2544
imp 2544 192
imp 2546 89
imp 2545 2547
imp 2548 89
imp 2516 2549
all 2550
all 2551
all 2552
spec 1505 419 2101
spec 2553 244 2554
spec 2466 5 2555
spec 2348 5 2556
spec 2246 1 2557
mp 2008 2558 2101
mp 2193 2101 2101
intro 2560
intro 2561
mp 2196 2559 2562
intro 2563
dne 2564
= 353 838
imp 2566 89
all 2567
imp 2568 89
+ 843 0
= 17 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 1997
imp 2578 89
imp 2579 89
imp 232 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
* 273 1286
s 2589
= 7 2590
imp 2591 89
all 2592
imp 2593 89
* 1 2590
+ 2595 5
= 1525 2596
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
imp 2594 2601
imp 2602 89
imp 2603 294
imp 2604 89
imp 2605 89
imp 1534 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 324
imp 2615 89
imp 2616 89
imp 253 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 1893 2625
all 2626
imp 2627 89
imp 1889 2628
imp 2629 89
imp 2630 89
imp 232 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 906 2640
= 112 0
imp 2642 89
all 2641
imp 2643 2644
imp 2644 2643
imp 2646 89
imp 2645 2647
+ 992 1
* 1363 5
s 2650
= 2649 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 419
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
= 7 272
imp 2665 89
all 2666
imp 2667 89
* 254 1714
s 2669
= 169 2670
imp 2671 89
all 2672
imp 2673 89
v n19
* 1 2670
+ 2676 17
= 2675 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2674 2682
imp 2683 89
* 1083 1714
s 2685
= 7 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 5
= 2675 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
imp 2699 294
imp 2700 89
imp 2701 89
imp 2684 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 324
imp 2711 89
imp 2712 89
imp 253 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 906 2721
all 2722
imp 2723 89
imp 1518 2724
imp 2725 89
imp 2726 89
imp 232 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 324
imp 2736 89
imp 2737 89
imp 253 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2668 2746
all 2747
imp 2748 89
imp 2664 2749
imp 2750 89
imp 2751 89
imp 232 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
* 273 5
s 2761
= 837 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 112
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
= 7 255
imp 2776 89
all 2777
imp 2778 89
* 254 2675
s 2780
= 169 2781
imp 2782 89
all 2783
imp 2784 89
v n20
* 1 2781
+ 2787 17
= 2786 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2785 2793
imp 2794 89
* 1083 2675
s 2796
= 7 2797
imp 2798 89
all 2799
imp 2800 89
* 1 2797
+ 2802 5
= 2786 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
imp 2801 2808
imp 2809 89
imp 2810 294
imp 2811 89
imp 2812 89
imp 2795 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 324
imp 2822 89
imp 2823 89
imp 253 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 906 2832
all 2833
imp 2834 89
imp 1518 2835
imp 2836 89
imp 2837 89
imp 232 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 324
imp 2847 89
imp 2848 89
imp 253 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2779 2857
all 2858
imp 2859 89
imp 2775 2860
imp 2861 89
imp 2862 89
imp 232 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
* 273 1525
s 2872
= 7 2873
imp 2874 89
all 2875
imp 2876 89
* 1 2873
+ 2878 5
= 1621 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2877 2884
imp 2885 89
imp 2886 294
imp 2887 89
imp 2888 89
imp 1630 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 324
imp 2898 89
imp 2899 89
imp 253 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 1893 2908
all 2909
imp 2910 89
imp 1889 2911
imp 2912 89
imp 2913 89
imp 232 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 1279 2923
all 2924
imp 192 2925
imp 2925 192
imp 2927 89
imp 2926 2928
imp 2929 89
imp 2871 2930
* 254 2786
s 2932
= 169 2933
imp 2934 89
all 2935
imp 2936 89
v n21
* 1 2933
+ 2939 17
= 2938 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2937 2945
imp 2946 89
* 1083 2786
s 2948
= 7 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 5
= 2938 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2962 294
imp 2963 89
imp 2964 89
imp 2947 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 324
imp 2974 89
imp 2975 89
imp 253 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 906 2984
all 2985
imp 2986 89
imp 1518 2987
imp 2988 89
imp 2989 89
imp 232 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 324
imp 2999 89
imp 3000 89
imp 253 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 1067 3009
all 3010
imp 3011 89
imp 851 3012
imp 3013 89
imp 3014 89
imp 232 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
* 273 1621
s 3024
= 7 3025
imp 3026 89
all 3027
imp 3028 89
* 1 3025
+ 3030 5
= 1707 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3029 3036
imp 3037 89
imp 3038 294
imp 3039 89
imp 3040 89
imp 2363 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 324
imp 3050 89
imp 3051 89
imp 253 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 1893 3060
all 3061
imp 3062 89
imp 1889 3063
imp 3064 89
imp 3065 89
imp 232 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 614 3075
all 3076
imp 192 3077
imp 3077 192
imp 3079 89
imp 3078 3080
imp 3081 89
imp 3023 3082
all 3083
v n22
= 3085 1623
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 1620 3090
imp 3091 89
= 3085 1638
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 1636 3097
imp 3098 89
imp 3099 294
imp 3100 89
imp 3101 89
imp 3092 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 324
imp 3111 89
imp 3112 89
imp 253 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 906 3121
all 3122
imp 3123 89
imp 1518 3124
imp 3125 89
imp 3126 89
imp 232 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 324
imp 3136 89
imp 3137 89
imp 253 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 1067 3146
all 3147
imp 3148 89
imp 851 3149
imp 3150 89
imp 3151 89
imp 232 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 1714 1901
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
imp 1899 3165
imp 3166 89
imp 3167 294
imp 3168 89
imp 3169 89
imp 2473 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 324
imp 3179 89
imp 3180 89
imp 253 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 1893 3189
all 3190
imp 3191 89
imp 1889 3192
imp 3193 89
imp 3194 89
imp 232 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 614 3204
all 3205
imp 192 3206
imp 3206 192
imp 3208 89
imp 3207 3209
imp 3210 89
imp 3160 3211
all 3212
all 3213
spec 1956 419 2101
spec 3214 244 3215
spec 3084 127 3216
spec 2931 112 3217
mp 2760 3218 2101
mp 2645 2101 2101
intro 3220
intro 3221
mp 2648 3219 3222
intro 3223
dne 3224
mp 2643 3225 2101
spec 2641 5 3226
mp 687 3227 2101
subst 1585 1 0 2101 2101
mp 2588 3228 3229
intro 3230
mp 192 2565 3231
spec 2191 17 3232
mp 2151 3233 2101
mp 2147 2101 3234
intro 3235
gen 3236
mp 2010 2105 3237
intro 3238
dne 3239
intro 3240
intro 3241
gen 3242
gen 3243
intro 3244
intro 3245
gen 3246
gen 3247
gen 3248
gen 3249
intro 3250
imp 362 1945
all 3252
imp 192 3253
imp 3253 192
imp 3255 89
imp 3254 3256
imp 3257 89
imp 1706 3258
all 3259
imp 1954 3260
all 3261
* 273 262
s 3263
= 7 3264
imp 3265 89
all 3266
imp 3267 89
* 1 3264
+ 3269 5
= 924 3270
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
imp 3268 3275
imp 3276 89
imp 3277 294
imp 3278 89
imp 3279 89
imp 1168 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 324
imp 3289 89
imp 3290 89
imp 253 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 1893 3299
all 3300
imp 3301 89
imp 1889 3302
imp 3303 89
imp 3304 89
imp 232 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 236 3314
all 3315
imp 192 3316
imp 3316 192
imp 3318 89
imp 3317 3319
imp 3320 89
imp 1610 3321
all 3322
ind 1954
spec 181 1 2101
= 169 0
imp 3326 89
all 3327
imp 3328 89
imp 97 186
imp 3329 3330
= 837 5
imp 3332 89
all 3333
imp 3334 89
imp 108 3335
imp 2151 3336
all 3337
spec 125 193 2101
spec 3338 0 3339
spec 3331 1 3340
mp 236 3341 2101
spec 97 1 2101
mp 97 3342 3343
mp 180 3325 3344
intro 3345
dne 3346
intro 3347
gen 3348
intro 3349
mp 3317 2101 3350
= 1 5
imp 236 1692
all 3353
imp 3354 89
imp 1153 3355
imp 3356 89
imp 3357 89
imp 232 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 1221
= 1707 1527
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 1524 3372
imp 3373 89
= 1707 1542
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
imp 1540 3379
imp 3380 89
imp 3381 294
imp 3382 89
imp 3383 89
imp 3374 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 324
imp 3393 89
imp 3394 89
imp 253 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 906 3403
all 3404
imp 3405 89
imp 1518 3406
imp 3407 89
imp 3408 89
imp 232 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 324
imp 3418 89
imp 3419 89
imp 253 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 236 3428
all 3429
imp 3430 89
imp 1153 3431
imp 3432 89
imp 3433 89
imp 232 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 1221
all 3443
spec 1613 17 2101
spec 3444 5 3445
spec 3367 1 3446
mp 1610 3447 2101
refl 1
law 3449
subst 3352 1 51 3448 3450
nz 0
law 3452
subst 192 51 1 3451 3453
intro 3454
mp 3318 3351 3455
intro 3456
intro 3457
gen 3458
mp 3323 3324 3459
= 837 1024
imp 3461 89
all 3462
imp 3463 89
+ 1029 112
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3464 3470
imp 3471 89
imp 906 2400
all 3473
imp 3474 89
imp 1518 3475
imp 3476 89
imp 3477 89
imp 232 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 324
imp 3487 89
imp 3488 89
imp 253 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 1041 3497
all 3498
imp 3499 89
imp 3472 3500
imp 3501 89
imp 3502 89
imp 232 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 735 2651
imp 3512 89
all 3513
imp 3514 89
+ 2656 127
= 17 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3515 3521
imp 3522 89
imp 3523 2749
imp 3524 89
imp 3525 89
imp 232 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
= 837 2651
imp 3535 89
all 3536
imp 3537 89
+ 2656 112
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3538 3544
imp 3545 89
imp 2668 1333
all 3547
imp 3548 89
imp 3546 3549
imp 3550 89
imp 3551 89
imp 232 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 1391
imp 3561 89
imp 3562 89
imp 3534 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3511 3571
imp 1246 1785
all 3573
imp 3574 89
imp 1242 3575
imp 3576 89
imp 3577 89
imp 232 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 1279 2857
all 3587
imp 3588 89
imp 1275 3589
imp 3590 89
imp 3591 89
imp 232 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
* 925 1286
s 3601
= 7 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 5
= 1525 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
imp 3615 294
imp 3616 89
imp 3617 89
imp 1534 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 324
imp 3627 89
imp 3628 89
imp 253 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 1279 3637
all 3638
imp 3639 89
imp 1811 3640
imp 3641 89
imp 3642 89
imp 232 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 1391
imp 3652 89
imp 3653 89
imp 3600 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3586 3662
all 3663
= 2675 1623
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 1620 3669
imp 3670 89
= 2675 1638
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 1636 3676
imp 3677 89
imp 3678 294
imp 3679 89
imp 3680 89
imp 3671 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3689 324
imp 3690 89
imp 3691 89
imp 253 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 906 3700
all 3701
imp 3702 89
imp 1518 3703
imp 3704 89
imp 3705 89
imp 232 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 324
imp 3715 89
imp 3716 89
imp 253 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 1246 3725
all 3726
imp 3727 89
imp 1242 3728
imp 3729 89
imp 3730 89
imp 232 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
= 2938 1716
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
imp 1713 3744
imp 3745 89
= 2938 1731
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 1729 3751
imp 3752 89
imp 3753 294
imp 3754 89
imp 3755 89
imp 3746 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 324
imp 3765 89
imp 3766 89
imp 253 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 906 3775
all 3776
imp 3777 89
imp 1518 3778
imp 3779 89
imp 3780 89
imp 232 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 324
imp 3790 89
imp 3791 89
imp 253 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 1279 3800
all 3801
imp 3802 89
imp 1275 3803
imp 3804 89
imp 3805 89
imp 232 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
= 1621 916
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
imp 913 3819
imp 3820 89
= 1621 933
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
imp 931 3826
imp 3827 89
imp 3828 294
imp 3829 89
imp 3830 89
imp 3821 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 324
imp 3840 89
imp 3841 89
imp 253 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 1279 3850
all 3851
imp 3852 89
imp 1811 3853
imp 3854 89
imp 3855 89
imp 232 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 1391
imp 3865 89
imp 3866 89
imp 3814 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3739 3875
all 3876
all 3877
spec 1840 112 2101
spec 3878 17 3879
spec 3664 5 3880
spec 3572 1 3881
mp 1706 3882 2101
= 7 418
imp 3884 89
all 3885
imp 3886 89
* 273 907
s 3888
= 7 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 5
= 914 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
imp 3902 294
imp 3903 89
imp 3904 89
imp 923 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 324
imp 3914 89
imp 3915 89
imp 253 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 1893 3924
all 3925
imp 3926 89
imp 1889 3927
imp 3928 89
imp 3929 89
imp 232 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3887 3939
all 3940
imp 1412 3941
imp 3941 1412
imp 3943 89
imp 3942 3944
imp 3945 89
= 17 0
imp 3947 89
* 273 914
s 3949
= 7 3950
imp 3951 89
all 3952
imp 3953 89
* 1 3950
+ 3955 5
= 1286 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3954 3961
imp 3962 89
imp 3963 294
imp 3964 89
imp 3965 89
imp 1295 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 324
imp 3975 89
imp 3976 89
imp 253 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 1893 3985
all 3986
imp 3987 89
imp 1889 3988
imp 3989 89
imp 3990 89
imp 232 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
imp 1246 4000
all 4001
imp 3948 4002
imp 4002 3948
imp 4004 89
imp 4003 4005
imp 4006 89
= 1 127
imp 4008 89
imp 3948 2644
imp 2644 3948
imp 4011 89
imp 4010 4012
+ 254 1
= 4014 2651
imp 4015 89
all 4016
imp 4017 89
+ 2656 244
= 17 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4018 4024
imp 4025 89
imp 4026 2749
imp 4027 89
imp 4028 89
imp 232 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
spec 2931 17 2101
mp 4037 4038 2101
mp 4010 2101 2101
intro 4040
intro 4041
mp 4013 4039 4042
intro 4043
dne 4044
= 69 0
imp 4046 89
= 485 0
imp 4048 89
imp 4049 2643
spec 1414 17 2101
spec 4050 5 4051
subst 192 112 69 2101 2101
mp 4047 4052 4053
mp 3948 4045 4054
spec 2641 1 4055
= 8 244
imp 4057 89
all 4058
imp 4059 89
spec 210 1 2101
spec 209 127 4061
spec 499 1 2101
spec 498 127 4063
mp 1246 4064 2101
mp 4060 4062 4065
mp 4009 4066 2101
mp 1067 4056 4067
mp 4000 2101 4068
intro 4069
imp 4049 192
spec 1417 17 2101
spec 4071 5 4072
mp 4047 4073 4053
= 353 2651
imp 4075 89
all 4076
imp 4077 89
+ 2656 0
= 17 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
imp 4086 3549
imp 4087 89
imp 4088 89
imp 232 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 3523 3549
imp 4098 89
imp 4099 89
imp 232 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
= 4014 2762
imp 4109 89
all 4110
imp 4111 89
+ 2767 244
= 17 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4112 4118
imp 4119 89
s 914
* 4121 1286
s 4122
= 7 4123
imp 4124 89
all 4125
imp 4126 89
* 1 4123
+ 4128 5
= 1525 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4127 4134
imp 4135 89
imp 4136 294
imp 4137 89
imp 4138 89
imp 1534 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 324
imp 4148 89
imp 4149 89
imp 253 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 2779 4158
all 4159
imp 4160 89
imp 4120 4161
imp 4162 89
imp 4163 89
imp 232 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 2775 4161
imp 4173 89
imp 4174 89
imp 232 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
= 17 1
imp 4183 4184
imp 4172 4185
* 1169 5
s 4187
= 735 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 127
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
= 7 262
imp 4202 89
all 4203
imp 4204 89
s 1286
* 4206 1525
s 4207
= 7 4208
imp 4209 89
all 4210
imp 4211 89
* 1 4208
+ 4213 5
= 1621 4214
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
imp 4221 294
imp 4222 89
imp 4223 89
imp 1630 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 324
imp 4233 89
imp 4234 89
imp 253 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4205 4243
all 4244
imp 4245 89
imp 4201 4246
imp 4247 89
imp 4248 89
imp 232 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
= 837 4188
imp 4258 89
all 4259
imp 4260 89
+ 4193 112
= 17 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 4269 4246
imp 4270 89
imp 4271 89
imp 232 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 104
imp 4257 4281
all 4282
s 1525
* 4284 1621
s 4285
= 7 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 5
= 1707 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 294
imp 4300 89
imp 4301 89
imp 2363 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 324
imp 4311 89
imp 4312 89
imp 253 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 906 4321
all 4322
imp 4323 89
imp 902 4324
imp 4325 89
imp 4326 89
imp 232 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 1518 4324
imp 4336 89
imp 4337 89
imp 232 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 104
imp 4335 4347
all 4348
all 4349
* 925 1707
s 4351
= 7 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 5
= 1714 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
imp 4365 294
imp 4366 89
imp 4367 89
imp 1723 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4376 324
imp 4377 89
imp 4378 89
imp 253 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 906 4387
all 4388
imp 4389 89
imp 902 4390
imp 4391 89
imp 4392 89
imp 232 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 1518 4390
imp 4402 89
imp 4403 89
imp 232 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
imp 4412 104
imp 4401 4413
all 4414
all 4415
all 4416
= 2675 916
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 913 4422
imp 4423 89
= 2675 933
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 931 4429
imp 4430 89
imp 4431 294
imp 4432 89
imp 4433 89
imp 4424 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 324
imp 4443 89
imp 4444 89
imp 253 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 906 4453
all 4454
imp 4455 89
imp 902 4456
imp 4457 89
imp 4458 89
imp 232 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 1518 4456
imp 4468 89
imp 4469 89
imp 232 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 104
imp 4467 4479
all 4480
all 4481
all 4482
all 4483
spec 1859 419 2101
spec 4484 244 4485
spec 4417 127 4486
spec 4350 127 4487
spec 4283 5 4488
spec 4186 0 4489
mp 4108 4490 2101
mp 4097 4491 2101
intro 4492
subst 2639 1 127 2101 2101
mp 4097 4493 4494
mp 1411 4074 4495
intro 4496
mp 4000 2101 4497
intro 4498
mp 4009 4070 4499
intro 4500
dne 4501
intro 4502
gen 4503
intro 4504
mp 4003 2101 4505
= 1 112
refl 17
law 4508
subst 4507 17 59 2101 4509
= 70 0
imp 4511 89
imp 192 4512
imp 3948 4513
spec 1458 5 2101
spec 4514 1 4515
imp 1067 4000
all 4517
imp 1412 4518
imp 4518 1412
imp 4520 89
imp 4519 4521
imp 3546 2749
imp 4523 89
imp 4524 89
imp 232 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 192 2644
imp 2644 192
imp 4535 89
imp 4534 4536
imp 4537 89
imp 4533 4538
spec 4539 5 2101
mp 1799 4540 2101
mp 4520 2101 2101
intro 4542
intro 4543
mp 4522 4541 4544
intro 4545
dne 4546
imp 1041 2640
spec 4548 1 2101
+ 244 1
= 4550 254
imp 4551 89
all 4552
imp 4553 89
+ 419 1
= 4555 5
imp 4556 89
all 4557
imp 4558 89
imp 4559 186
imp 855 4560
spec 3338 127 3339
spec 4561 418 4562
mp 1067 4563 2101
spec 102 127 2101
mp 4554 4564 4565
mp 1246 4549 4566
intro 4567
gen 4568
mp 4518 4547 4569
mp 1412 4516 4570
= 353 1262
imp 4572 89
all 4573
imp 4574 89
+ 1267 0
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 1814
imp 4584 89
imp 4585 89
imp 232 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 735 418
imp 4595 89
all 4596
imp 4597 89
spec 4001 112 2101
spec 92 237 2101
mp 4598 4599 4600
subst 3560 1 0 2101 2101
mp 4594 4601 4602
intro 4603
mp 192 4571 4604
subst 192 59 17 4510 4605
intro 4606
mp 4004 4506 4607
intro 4608
intro 4609
mp 1390 2101 2101
intro 4611
intro 4612
mp 1826 2101 4613
intro 4614
dne 4615
mp 1390 4610 4616
intro 4617
mp 1825 2101 2101
intro 4619
intro 4620
mp 1826 2101 4621
intro 4622
dne 4623
mp 1825 4618 4624
intro 4625
mp 1827 2101 2101
intro 4627
intro 4628
mp 1829 2101 4629
intro 4630
dne 4631
mp 1827 4626 4632
intro 4633
mp 1799 2101 2101
intro 4635
intro 4636
mp 1829 2101 4637
intro 4638
dne 4639
mp 1799 4634 4640
intro 4641
mp 1830 4642 2101
mp 4007 2101 4643
intro 4644
gen 4645
mp 1832 2101 4646
intro 4647
dne 4648
mp 3946 2101 4649
intro 4650
gen 4651
mp 1835 3883 4652
intro 4653
dne 4654
intro 4655
gen 4656
intro 4657
gen 4658
mp 3262 3460 4659
gen 4660
gen 4661
mp 1957 3251 4662
intro 4663
= 735 1024
imp 4665 89
all 4666
imp 4667 89
+ 1029 127
= 17 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
imp 4676 1044
imp 4677 89
imp 4678 89
imp 232 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 3472 1044
imp 4688 89
imp 4689 89
imp 232 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 104
imp 4687 4699
all 4700
all 4701
imp 1856 4702
all 4703
= 735 219
imp 4705 89
all 4706
imp 4707 89
+ 224 127
= 17 4709
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
imp 4708 4714
imp 4715 89
imp 236 1120
all 4717
imp 4718 89
imp 4716 4719
imp 4720 89
imp 4721 89
imp 232 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 1153 4719
imp 4731 89
imp 4732 89
imp 232 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 104
imp 4730 4742
all 4743
all 4744
ind 1856
imp 236 962
all 4747
imp 4748 89
imp 1153 4749
imp 4750 89
imp 4751 89
imp 232 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 1221
imp 236 1994
all 4762
imp 4763 89
imp 1153 4764
imp 4765 89
imp 4766 89
imp 232 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 1221
all 4776
= 1525 1161
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 1159 4782
imp 4783 89
= 1525 1177
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 1175 4789
imp 4790 89
imp 4791 294
imp 4792 89
imp 4793 89
imp 4784 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 324
imp 4803 89
imp 4804 89
imp 253 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 236 4813
all 4814
imp 4815 89
imp 1153 4816
imp 4817 89
imp 4818 89
imp 232 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 1221
all 4828
all 4829
spec 1225 127 2101
spec 4830 112 4831
spec 4777 17 4832
spec 4761 1 4833
mp 4741 4834 2101
subst 3352 1 51 4835 3450
spec 4761 5 4833
mp 4730 4837 2101
subst 4184 51 1 4836 4838
intro 4839
intro 4840
gen 4841
gen 4842
mp 4745 4746 4843
imp 2668 4158
all 4845
imp 4846 89
imp 3523 4847
imp 4848 89
imp 4849 89
imp 232 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
* 1363 255
s 4859
= 169 4860
imp 4861 89
all 4862
imp 4863 89
* 1 4860
+ 4865 17
= 262 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 4864 4871
imp 4872 89
imp 4873 297
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
= 112 59
imp 4882 89
imp 4881 4883
imp 4884 89
imp 4885 89
imp 4858 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
s 992
* 4894 5
s 4895
= 837 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 112
= 17 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
= 7 1363
imp 4910 89
all 4911
imp 4912 89
imp 4913 1333
all 4914
imp 4915 89
imp 4909 4916
imp 4917 89
imp 4918 89
imp 232 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 735 2762
imp 4928 89
all 4929
imp 4930 89
+ 2767 127
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 2779 4243
all 4940
imp 4941 89
imp 4939 4942
imp 4943 89
imp 4944 89
imp 232 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4950 89
all 4951
imp 4952 89
= 169 3264
imp 4954 89
all 4955
imp 4956 89
+ 3269 17
= 924 4958
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
imp 4957 4963
imp 4964 89
imp 4965 1187
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 1391
imp 4974 89
imp 4975 89
imp 4953 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4927 4984
imp 1246 4158
all 4986
imp 4987 89
imp 1242 4988
imp 4989 89
imp 4990 89
imp 232 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 1279 4321
all 5000
imp 5001 89
imp 1275 5002
imp 5003 89
imp 5004 89
imp 232 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
* 992 924
s 5014
= 169 5015
imp 5016 89
all 5017
imp 5018 89
* 1 5015
+ 5020 17
= 907 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5019 5026
imp 5027 89
imp 5028 1101
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 1391
imp 5037 89
imp 5038 89
imp 5013 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 4999 5047
all 5048
imp 1246 1667
all 5050
imp 5051 89
imp 1242 5052
imp 5053 89
imp 5054 89
imp 232 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
* 1296 1707
s 5064
= 7 5065
imp 5066 89
all 5067
imp 5068 89
* 1 5065
+ 5070 5
= 1714 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5069 5076
imp 5077 89
imp 5078 294
imp 5079 89
imp 5080 89
imp 1723 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 324
imp 5090 89
imp 5091 89
imp 253 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 1279 5100
all 5101
imp 5102 89
imp 1275 5103
imp 5104 89
imp 5105 89
imp 232 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
= 169 2431
imp 5115 89
all 5116
imp 5117 89
+ 2436 17
= 914 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5118 5124
imp 5125 89
* 1363 907
s 5127
= 7 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 5
= 914 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
imp 5141 294
imp 5142 89
imp 5143 89
imp 5126 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5152 1391
imp 5153 89
imp 5154 89
imp 5114 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5063 5163
all 5164
all 5165
imp 1246 2081
all 5167
imp 5168 89
imp 1242 5169
imp 5170 89
imp 5171 89
imp 232 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
= 2675 1288
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 1285 5185
imp 5186 89
= 2675 1304
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 1302 5192
imp 5193 89
imp 5194 294
imp 5195 89
imp 5196 89
imp 5187 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 324
imp 5206 89
imp 5207 89
imp 253 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 1279 5216
all 5217
imp 5218 89
imp 1275 5219
imp 5220 89
imp 5221 89
imp 232 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
= 1286 1355
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 1353 5235
imp 5236 89
= 1286 1371
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 1369 5242
imp 5243 89
imp 5244 294
imp 5245 89
imp 5246 89
imp 5237 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 1391
imp 5256 89
imp 5257 89
imp 5230 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5180 5266
all 5267
all 5268
all 5269
spec 1407 244 2101
spec 5270 127 5271
spec 5166 112 5272
spec 5049 17 5273
spec 4985 5 5274
mp 4687 5275 2101
= 112 17
imp 4205 4321
all 5278
imp 5279 89
imp 4201 5280
imp 5281 89
imp 5282 89
imp 232 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
* 1169 924
s 5292
= 169 5293
imp 5294 89
all 5295
imp 5296 89
* 1 5293
+ 5298 17
= 907 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 5297 5304
imp 5305 89
imp 5306 1101
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
= 127 59
imp 5315 89
imp 5314 5316
imp 5317 89
imp 5318 89
imp 5291 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
s 1363
* 5327 5
s 5328
= 4014 5329
imp 5330 89
all 5331
imp 5332 89
* 1 5329
+ 5334 244
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5333 5340
imp 5341 89
= 7 273
imp 5343 89
all 5344
imp 5345 89
imp 5346 4158
all 5347
imp 5348 89
imp 5342 5349
imp 5350 89
imp 5351 89
imp 232 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
s 273
* 5361 5
s 5362
= 837 5363
imp 5364 89
all 5365
imp 5366 89
* 1 5363
+ 5368 112
= 17 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5367 5374
imp 5375 89
= 7 1169
imp 5377 89
all 5378
imp 5379 89
imp 5380 4243
all 5381
imp 5382 89
imp 5376 5383
imp 5384 89
imp 5385 89
imp 232 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
* 1083 5
s 5395
= 735 5396
imp 5397 89
all 5398
imp 5399 89
* 1 5396
+ 5401 127
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5400 5407
imp 5408 89
= 7 924
imp 5410 89
all 5411
imp 5412 89
s 1621
* 5414 1707
s 5415
= 7 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 5
= 1714 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
imp 5429 294
imp 5430 89
imp 5431 89
imp 1723 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 324
imp 5441 89
imp 5442 89
imp 253 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 5413 5451
all 5452
imp 5453 89
imp 5409 5454
imp 5455 89
imp 5456 89
imp 232 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
* 1083 907
s 5466
= 169 5467
imp 5468 89
all 5469
imp 5470 89
* 1 5467
+ 5472 17
= 914 5473
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 5471 5478
imp 5479 89
imp 5480 943
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 1391
imp 5489 89
imp 5490 89
imp 5465 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5394 5499
imp 1246 4321
all 5501
imp 5502 89
imp 1242 5503
imp 5504 89
imp 5505 89
imp 232 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
all 5512
imp 5513 89
s 1707
* 5515 1714
s 5516
= 7 5517
imp 5518 89
all 5519
imp 5520 89
* 1 5517
+ 5522 5
= 2675 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5521 5528
imp 5529 89
imp 5530 294
imp 5531 89
imp 5532 89
imp 2684 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 324
imp 5542 89
imp 5543 89
imp 253 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 1279 5552
all 5553
imp 5554 89
imp 1275 5555
imp 5556 89
imp 5557 89
imp 232 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
* 992 914
s 5567
= 169 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 17
= 1286 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
imp 5581 1314
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 1391
imp 5590 89
imp 5591 89
imp 5566 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5514 5600
all 5601
imp 1246 1760
all 5603
imp 5604 89
imp 1242 5605
imp 5606 89
imp 5607 89
imp 232 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
* 1296 2675
s 5617
= 7 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 5
= 2786 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
imp 5631 294
imp 5632 89
imp 5633 89
imp 2795 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 324
imp 5643 89
imp 5644 89
imp 253 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 1279 5653
all 5654
imp 5655 89
imp 1275 5656
imp 5657 89
imp 5658 89
imp 232 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
* 992 1286
s 5668
= 169 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 17
= 1525 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
* 1363 1286
s 5683
= 7 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 5
= 1525 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
imp 5697 294
imp 5698 89
imp 5699 89
imp 5682 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 1391
imp 5709 89
imp 5710 89
imp 5667 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5616 5719
all 5720
all 5721
= 2675 1075
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 1073 5727
imp 5728 89
= 2675 1091
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 1089 5734
imp 5735 89
imp 5736 294
imp 5737 89
imp 5738 89
imp 5729 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 324
imp 5748 89
imp 5749 89
imp 253 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 1246 5758
all 5759
imp 5760 89
imp 1242 5761
imp 5762 89
imp 5763 89
imp 232 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
= 2938 1288
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 1285 5777
imp 5778 89
= 2938 1304
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 1302 5784
imp 5785 89
imp 5786 294
imp 5787 89
imp 5788 89
imp 5779 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 324
imp 5798 89
imp 5799 89
imp 253 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 1279 5808
all 5809
imp 5810 89
imp 1275 5811
imp 5812 89
imp 5813 89
imp 232 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
= 1621 1355
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 1353 5827
imp 5828 89
= 1621 1371
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 1369 5834
imp 5835 89
imp 5836 294
imp 5837 89
imp 5838 89
imp 5829 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 1391
imp 5848 89
imp 5849 89
imp 5822 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5772 5858
all 5859
all 5860
all 5861
spec 1407 426 2101
spec 5862 419 5863
spec 5722 244 5864
spec 5602 127 5865
spec 5500 17 5866
mp 5360 5867 2101
= 127 112
= 244 127
= 419 1
= 1019 1
= 1 244
refl 127
law 5874
subst 5873 127 59 2101 5875
* 1 112
= 5877 69
= 2649 4188
imp 5879 89
all 5880
imp 5881 89
+ 4193 419
= 17 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
imp 5890 5280
imp 5891 89
imp 5892 89
imp 232 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
+ 1363 1
= 5902 5396
imp 5903 89
all 5904
imp 5905 89
+ 5401 426
= 17 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5906 5912
imp 5913 89
imp 5914 5454
imp 5915 89
imp 5916 89
imp 232 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
= 837 5396
imp 5926 89
all 5927
imp 5928 89
+ 5401 112
= 17 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5929 5935
imp 5936 89
imp 5937 5454
imp 5938 89
imp 5939 89
imp 232 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
= 127 1
imp 5948 5949
imp 5925 5950
* 925 5
s 5952
= 735 5953
imp 5954 89
all 5955
imp 5956 89
* 1 5953
+ 5958 127
= 17 5959
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 5957 5964
imp 5965 89
= 7 907
imp 5967 89
all 5968
imp 5969 89
imp 5970 5552
all 5971
imp 5972 89
imp 5966 5973
imp 5974 89
imp 5975 89
imp 232 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
= 837 5953
imp 5985 89
all 5986
imp 5987 89
+ 5958 112
= 17 5989
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
imp 5988 5994
imp 5995 89
imp 5996 5973
imp 5997 89
imp 5998 89
imp 232 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 104
imp 5984 6008
all 6009
spec 6010 112 2101
spec 5951 5 6011
mp 5901 6012 2101
mp 5291 6013 2101
refl 112
law 6015
subst 4008 112 5 6014 6016
= 70 69
+ 5 127
= 6019 1
imp 6020 89
+ 1 127
= 6022 5
imp 6021 6023
imp 6024 89
imp 1098 6025
imp 6026 89
imp 6027 89
imp 5306 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
+ 5 244
= 6037 1
imp 6038 89
+ 1 244
= 6040 5
imp 6039 6041
imp 6042 89
imp 940 6043
imp 6044 89
imp 6045 89
imp 5480 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
= 112 1
imp 5488 6055
imp 6054 6056
* 925 914
s 6058
= 169 6059
imp 6060 89
all 6061
imp 6062 89
* 1 6059
+ 6064 17
= 1286 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6063 6070
imp 6071 89
imp 1311 1436
imp 6073 89
imp 6074 89
imp 6072 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6072 1314
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 104
imp 6083 6092
all 6093
imp 4136 1436
imp 6095 89
imp 6096 89
imp 1534 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 4147 104
imp 6105 6106
all 6107
all 6108
* 992 1525
s 6110
= 7 6111
imp 6112 89
all 6113
imp 6114 89
* 1 6111
+ 6116 5
= 1621 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6115 6122
imp 6123 89
imp 6124 1436
imp 6125 89
imp 6126 89
imp 1630 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6124 294
imp 6136 89
imp 6137 89
imp 1630 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 104
imp 6135 6147
all 6148
all 6149
all 6150
= 1707 984
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 982 6156
imp 6157 89
= 1707 1000
imp 6159 89
all 6160
imp 6161 89
imp 6162 89
imp 998 6163
imp 6164 89
imp 6165 1436
imp 6166 89
imp 6167 89
imp 6158 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6165 294
imp 6177 89
imp 6178 89
imp 6158 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 104
imp 6176 6188
all 6189
all 6190
all 6191
all 6192
spec 1454 255 2101
spec 6193 272 6194
spec 6151 426 6195
spec 6109 419 6196
spec 6094 17 6197
spec 6057 1 6198
mp 6036 6199 2101
mp 5314 6200 2101
subst 4507 17 1 6201 4509
refl 59
law 6203
subst 6018 1 17 6202 6204
subst 5878 5 112 6017 6205
subst 5872 59 127 5876 6206
subst 5871 541 127 6207 2101
intro 6208
mp 5315 2101 2101
intro 6210
intro 6211
mp 5317 2101 6212
intro 6213
dne 6214
mp 5315 6209 6215
intro 6216
mp 5314 2101 2101
intro 6218
intro 6219
mp 5317 2101 6220
intro 6221
dne 6222
mp 5314 6217 6223
intro 6224
mp 5318 2101 2101
intro 6226
intro 6227
mp 5320 2101 6228
intro 6229
dne 6230
mp 5318 6225 6231
intro 6232
mp 5291 2101 2101
intro 6234
intro 6235
mp 5320 2101 6236
intro 6237
dne 6238
mp 5291 6233 6239
intro 6240
mp 5321 6241 2101
mp 5870 2101 6242
intro 6243
gen 6244
mp 5323 2101 6245
intro 6246
dne 6247
mp 5869 2101 6248
intro 6249
gen 6250
mp 5326 5868 6251
intro 6252
dne 6253
intro 6254
mp 4882 2101 2101
intro 6256
intro 6257
mp 4884 2101 6258
intro 6259
dne 6260
mp 4882 6255 6261
intro 6262
mp 4881 2101 2101
intro 6264
intro 6265
mp 4884 2101 6266
intro 6267
dne 6268
mp 4881 6263 6269
intro 6270
mp 4885 2101 2101
intro 6272
intro 6273
mp 4887 2101 6274
intro 6275
dne 6276
mp 4885 6271 6277
intro 6278
mp 4858 2101 2101
intro 6280
intro 6281
mp 4887 2101 6282
intro 6283
dne 6284
mp 4858 6279 6285
intro 6286
mp 4888 6287 2101
mp 5277 2101 6288
intro 6289
gen 6290
mp 4890 2101 6291
intro 6292
dne 6293
mp 37 2101 6294
intro 6295
gen 6296
mp 4893 5276 6297
intro 6298
dne 6299
intro 6300
intro 6301
gen 6302
gen 6303
intro 6304
gen 6305
mp 4704 4844 6306
gen 6307
gen 6308
gen 6309
mp 1860 4664 6310
intro 6311
imp 3560 4883
imp 6313 89
imp 6314 89
imp 3534 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 4939 2860
imp 6324 89
imp 6325 89
imp 232 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 4183 5316
imp 6335 89
imp 6336 89
imp 6334 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
* 992 112
s 6346
= 169 6347
imp 6348 89
all 6349
imp 6350 89
* 1 6347
+ 6352 17
= 127 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
imp 6351 6358
imp 6359 89
* 4894 112
s 6361
= 307 6362
imp 6363 89
all 6364
imp 6365 89
* 1 6362
+ 6367 69
= 127 6368
imp 6369 89
all 6370
imp 6371 89
imp 6372 89
imp 6366 6373
imp 6374 89
imp 6375 89
imp 4183 6376
imp 6377 89
imp 6378 89
imp 6360 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
spec 1693 112 2101
mp 4598 6387 4600
imp 4205 3009
all 6389
imp 6390 89
imp 4201 6391
imp 6392 89
imp 6393 89
imp 232 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
= 244 59
imp 6403 89
imp 4280 6404
imp 6405 89
imp 6406 89
imp 6402 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
* 254 2938
s 6416
= 169 6417
imp 6418 89
all 6419
imp 6420 89
* 1 6417
+ 6422 17
= 3085 6423
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 6421 6428
imp 6429 89
* 1083 2938
s 6431
= 7 6432
imp 6433 89
all 6434
imp 6435 89
* 1 6432
+ 6437 5
= 3085 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6436 6443
imp 6444 89
imp 6445 294
imp 6446 89
imp 6447 89
imp 6430 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 324
imp 6457 89
imp 6458 89
imp 253 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 906 6467
all 6468
imp 6469 89
imp 1518 6470
imp 6471 89
imp 6472 89
imp 232 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 324
imp 6482 89
imp 6483 89
imp 253 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
imp 5413 6492
all 6493
imp 6494 89
imp 5409 6495
imp 6496 89
imp 6497 89
imp 232 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 5413 4321
all 6507
imp 6508 89
imp 5937 6509
imp 6510 89
imp 6511 89
imp 232 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
= 419 59
imp 6521 89
imp 6520 6522
imp 6523 89
imp 6524 89
imp 6506 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
= 4014 4188
imp 6534 89
all 6535
imp 6536 89
+ 4193 244
= 17 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 6537 6543
imp 6544 89
imp 6545 6391
imp 6546 89
imp 6547 89
imp 232 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
= 244 70
imp 6557 89
imp 4280 6558
imp 6559 89
imp 6560 89
imp 6556 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
spec 6531 5 2101
spec 6564 1 2101
= 244 225
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 223 6573
imp 6574 89
= 244 3539
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 3538 6580
imp 6581 89
= 272 246
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 243 6587
imp 6588 89
= 272 316
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 314 6594
imp 6595 89
imp 6596 89
imp 2735 6597
imp 6598 89
imp 6599 89
imp 6589 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 2668 6608
all 6609
imp 6610 89
imp 6582 6611
imp 6612 89
imp 6613 89
imp 6575 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
spec 6332 112 2101
* 51 112
s 6621
= 217 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 51
= 127 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
* 237 419
s 6636
= 169 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 17
= 426 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
* 308 419
s 6651
= 307 6652
imp 6653 89
all 6654
imp 6655 89
* 1 6652
+ 6657 69
= 426 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
imp 6665 89
imp 1774 6666
imp 6667 89
imp 6668 89
imp 6650 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 1279 6677
all 6678
imp 6679 89
imp 6360 6680
imp 6681 89
imp 6682 89
imp 6635 6683
imp 6684 89
spec 6617 17 2101
mp 6635 2101 2101
mp 6360 2101 2101
* 308 426
s 6689
= 307 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 69
= 272 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
imp 6703 89
imp 2735 6704
imp 6705 89
imp 6706 89
imp 1474 6707
imp 6708 89
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 5346 6715
spec 6716 1 2101
+ 426 1
= 6718 1363
imp 6719 89
all 6720
imp 6721 89
= 169 272
imp 6723 89
all 6724
imp 6725 89
+ 272 1
= 6727 5
imp 6728 89
all 6729
imp 6730 89
imp 6731 186
imp 6726 6732
spec 3338 419 3339
spec 6733 992 6734
mp 1279 6735 2101
spec 102 419 2101
mp 6722 6736 6737
mp 4913 6717 6738
intro 6739
gen 6740
mp 6679 6688 6741
intro 6742
mp 6682 6687 6743
intro 6744
mp 6685 6686 6745
intro 6746
mp 6619 6620 6747
intro 6748
mp 6334 2101 6749
mp 4183 2101 2101
= 4014 6362
imp 6752 89
all 6753
imp 6754 89
+ 6367 244
= 127 6756
imp 6757 89
all 6758
imp 6759 89
imp 6760 89
imp 6755 6761
imp 6762 89
* 5327 127
s 6764
= 2649 6765
imp 6766 89
all 6767
imp 6768 89
* 1 6765
+ 6770 419
= 244 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 89
imp 6769 6776
imp 6777 89
= 7 6765
imp 6779 89
all 6780
imp 6781 89
+ 6770 5
= 244 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
= 244 1
imp 6790 6791
imp 6778 6792
* 5361 244
s 6794
= 169 6795
imp 6796 89
all 6797
imp 6798 89
* 1 6795
+ 6800 17
= 419 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6799 6806
imp 6807 89
= 7 6795
imp 6809 89
all 6810
imp 6811 89
+ 6800 5
= 419 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6812 6818
imp 6819 89
imp 6820 104
imp 6808 6821
all 6822
= 7 6637
imp 6824 89
all 6825
imp 6826 89
+ 6642 5
= 426 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
imp 6835 104
imp 6650 6836
all 6837
all 6838
= 272 789
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 788 6844
imp 6845 89
imp 6846 104
imp 6589 6847
all 6848
all 6849
all 6850
spec 802 112 2101
spec 6851 17 6852
spec 6839 254 6853
spec 6823 127 6854
spec 6793 59 6855
mp 6763 6856 2101
mp 6375 6857 2101
mp 5315 6751 6858
intro 6859
mp 6336 6750 6860
intro 6861
mp 6339 6568 6862
intro 6863
mp 6566 6567 6864
intro 6865
intro 6866
mp 6375 2101 2101
intro 6868
intro 6869
mp 6377 2101 6870
intro 6871
dne 6872
mp 6375 6867 6873
intro 6874
intro 6751
intro 6876
mp 6377 2101 6877
intro 6878
dne 6879
mp 4183 6875 6880
intro 6881
mp 6378 2101 2101
intro 6883
intro 6884
mp 6380 2101 6885
intro 6886
dne 6887
mp 6378 6882 6888
intro 6889
intro 6688
intro 6891
mp 6380 2101 6892
intro 6893
dne 6894
mp 6360 6890 6895
intro 6896
mp 6381 6897 2101
mp 6533 2101 6898
intro 6899
gen 6900
mp 6383 2101 6901
intro 6902
dne 6903
mp 6415 2101 6904
intro 6905
gen 6906
mp 6386 6388 6907
intro 6908
dne 6909
intro 6910
mp 1694 2101 2101
intro 6912
intro 6913
mp 1696 2101 6914
intro 6915
dne 6916
mp 1694 6911 6917
intro 6918
mp 1242 2101 2101
intro 6920
intro 6921
mp 1696 2101 6922
intro 6923
dne 6924
mp 1242 6919 6925
intro 6926
mp 1697 2101 2101
intro 6928
intro 6929
mp 1699 2101 6930
intro 6931
dne 6932
mp 1697 6927 6933
intro 6934
mp 232 2101 2101
intro 6936
intro 6937
mp 1699 2101 6938
intro 6939
dne 6940
mp 232 6935 6941
intro 6942
mp 1700 6943 2101
mp 6345 2101 6944
intro 6945
gen 6946
mp 1702 2101 6947
intro 6948
dne 6949
mp 6323 2101 6950
intro 6951
gen 6952
mp 1705 2101 6953
intro 6954
dne 6955
intro 6956
gen 6957
gen 6958
gen 6959
gen 6960
mp 1841 6312 6961
intro 6962
= 5 51
= 17 51
* 51 17
s 6966
= 735 6967
imp 6968 89
all 6969
imp 6970 89
* 1 6967
+ 6972 127
= 112 6973
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 6971 6978
imp 6979 89
= 7 6967
imp 6981 89
all 6982
imp 6983 89
+ 6972 5
= 112 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
imp 6992 6055
imp 6980 6993
= 169 6622
imp 6995 89
all 6996
imp 6997 89
+ 6627 17
= 127 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6998 7004
imp 7005 89
= 7 6622
imp 7007 89
all 7008
imp 7009 89
+ 6627 5
= 127 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
imp 7018 104
imp 7006 7019
all 7020
= 419 246
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 243 7026
imp 7027 89
= 419 789
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 788 7033
imp 7034 89
imp 7035 104
imp 7028 7036
all 7037
all 7038
all 7039
spec 802 5 2101
spec 7040 1 7041
spec 800 0 7042
spec 7021 17 7043
spec 6994 51 7044
mp 1153 7045 2101
mp 232 7046 2101
intro 7047
mp 1598 2101 2101
intro 7049
intro 7050
mp 1600 2101 7051
intro 7052
dne 7053
mp 1598 7048 7054
intro 7055
mp 1153 2101 2101
intro 7057
intro 7058
mp 1600 2101 7059
intro 7060
dne 7061
mp 1153 7056 7062
intro 7063
mp 1601 2101 2101
intro 7065
intro 7066
mp 1603 2101 7067
intro 7068
dne 7069
mp 1601 7064 7070
intro 7071
mp 1603 2101 6938
intro 7073
dne 7074
mp 232 7072 7075
intro 7076
mp 1604 7077 2101
mp 6965 2101 7078
intro 7079
gen 7080
mp 1606 2101 7081
intro 7082
dne 7083
mp 6964 2101 7084
intro 7085
gen 7086
mp 1609 2101 7087
intro 7088
dne 7089
intro 7090
gen 7091
gen 7092
gen 7093
mp 1614 6963 7094
intro 7095
imp 362 1493
all 7097
imp 192 7098
imp 7098 192
imp 7100 89
imp 7099 7101
imp 7102 89
imp 1260 7103
all 7104
imp 1502 7105
all 7106
imp 450 1481
imp 7108 89
imp 7109 89
imp 6650 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 236 7119
all 7120
imp 192 7121
imp 7121 192
imp 7123 89
imp 7122 7124
imp 7125 89
imp 1220 7126
all 7127
ind 1502
mp 7122 2101 3350
imp 4741 1221
* 1169 907
s 7132
= 7 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 5
= 914 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
imp 7146 294
imp 7147 89
imp 7148 89
imp 923 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 324
imp 7158 89
imp 7159 89
imp 253 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 236 7168
all 7169
imp 7170 89
imp 1153 7171
imp 7172 89
imp 7173 89
imp 232 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 1221
all 7183
= 1286 1161
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 1159 7189
imp 7190 89
= 1286 1177
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 1175 7196
imp 7197 89
imp 7198 294
imp 7199 89
imp 7200 89
imp 7191 7201
imp 7202 89
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 324
imp 7210 89
imp 7211 89
imp 253 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 236 7220
all 7221
imp 7222 89
imp 1153 7223
imp 7224 89
imp 7225 89
imp 232 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 1221
all 7235
all 7236
spec 1225 112 2101
spec 7237 17 7238
spec 7184 5 7239
spec 7131 1 7240
mp 1220 7241 2101
subst 3352 1 51 7242 3450
subst 192 51 1 7243 3453
intro 7244
mp 7123 7130 7245
intro 7246
intro 7247
gen 7248
mp 7128 7129 7249
imp 4881 1391
imp 7251 89
imp 7252 89
imp 4858 7253
imp 7254 89
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 4698 7261
imp 1246 1333
all 7263
imp 7264 89
imp 1242 7265
imp 7266 89
imp 7267 89
imp 232 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
all 7274
imp 7275 89
imp 1279 4243
all 7277
imp 7278 89
imp 1275 7279
imp 7280 89
imp 7281 89
imp 232 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
= 169 2213
imp 7291 89
all 7292
imp 7293 89
+ 2218 17
= 924 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7294 7300
imp 7301 89
imp 7302 1187
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 1391
imp 7311 89
imp 7312 89
imp 7290 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7276 7321
all 7322
imp 1246 1571
all 7324
imp 7325 89
imp 1242 7326
imp 7327 89
imp 7328 89
imp 232 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
* 1296 1621
s 7338
= 7 7339
imp 7340 89
all 7341
imp 7342 89
* 1 7339
+ 7344 5
= 1707 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7343 7350
imp 7351 89
imp 7352 294
imp 7353 89
imp 7354 89
imp 2363 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
imp 7363 324
imp 7364 89
imp 7365 89
imp 253 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
imp 1279 7374
all 7375
imp 7376 89
imp 1275 7377
imp 7378 89
imp 7379 89
imp 232 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 2327 294
imp 7389 89
imp 7390 89
imp 5028 7391
imp 7392 89
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 1391
imp 7400 89
imp 7401 89
imp 7388 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7337 7410
all 7411
all 7412
= 1621 1075
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 1073 7418
imp 7419 89
= 1621 1091
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 1089 7425
imp 7426 89
imp 7427 294
imp 7428 89
imp 7429 89
imp 7420 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 324
imp 7439 89
imp 7440 89
imp 253 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
imp 1246 7449
all 7450
imp 7451 89
imp 1242 7452
imp 7453 89
imp 7454 89
imp 232 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
= 1714 1288
imp 7464 89
all 7465
imp 7466 89
imp 7467 89
imp 1285 7468
imp 7469 89
= 1714 1304
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 1302 7475
imp 7476 89
imp 7477 294
imp 7478 89
imp 7479 89
imp 7470 7480
imp 7481 89
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
all 7486
imp 7487 89
imp 7488 324
imp 7489 89
imp 7490 89
imp 253 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 1279 7499
all 7500
imp 7501 89
imp 1275 7502
imp 7503 89
imp 7504 89
imp 232 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
= 914 1355
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 1353 7518
imp 7519 89
= 914 1371
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
imp 1369 7525
imp 7526 89
imp 7527 294
imp 7528 89
imp 7529 89
imp 7520 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 1391
imp 7539 89
imp 7540 89
imp 7513 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7463 7549
all 7550
all 7551
all 7552
spec 1407 127 2101
spec 7553 112 7554
spec 7413 17 7555
spec 7323 5 7556
spec 7262 1 7557
mp 1260 7558 2101
* 237 272
s 7560
= 169 7561
imp 7562 89
all 7563
imp 7564 89
* 1 7561
+ 7566 17
= 255 7567
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 7565 7572
imp 7573 89
imp 1378 1481
imp 7575 89
imp 7576 89
imp 7574 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 3887 7586
all 7587
imp 1412 7588
imp 7588 1412
imp 7590 89
imp 7589 7591
imp 7592 89
imp 288 1481
imp 7594 89
imp 7595 89
imp 2166 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 1246 7605
all 7606
imp 3948 7607
imp 7607 3948
imp 7609 89
imp 7608 7610
imp 7611 89
imp 1184 1481
imp 7613 89
imp 7614 89
imp 2211 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 906 7624
all 7625
imp 3948 7626
imp 7626 3948
imp 7628 89
imp 7627 7629
imp 4026 4847
imp 7631 89
imp 7632 89
imp 232 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 2775 4942
imp 7642 89
imp 7643 89
imp 232 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 1098 1481
imp 7653 89
imp 7654 89
imp 2312 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 1279 7664
all 7665
imp 192 7666
imp 7666 192
imp 7668 89
imp 7667 7669
imp 7670 89
imp 7652 7671
spec 7672 17 2101
mp 7641 7673 2101
mp 7627 2101 2101
intro 7675
intro 7676
mp 7630 7674 7677
intro 7678
dne 7679
mp 3948 7680 4054
spec 7625 1 7681
mp 1067 7682 4067
mp 7605 2101 7683
intro 7684
imp 4873 7596
imp 7686 89
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 288 1436
imp 7694 89
imp 7695 89
imp 4873 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 1184 6025
imp 7705 89
imp 7706 89
imp 4965 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 4973 4184
imp 7715 7716
imp 1098 1436
imp 7718 89
imp 7719 89
imp 5306 7720
imp 7721 89
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 5314 104
imp 7728 7729
all 7730
imp 940 1436
imp 7732 89
imp 7733 89
imp 923 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
all 7740
imp 7741 89
imp 951 104
imp 7742 7743
all 7744
all 7745
= 7 5568
imp 7747 89
all 7748
imp 7749 89
+ 5573 5
= 1286 7751
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 7750 7756
imp 7757 89
imp 7758 1436
imp 7759 89
imp 7760 89
imp 1295 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 7758 294
imp 7770 89
imp 7771 89
imp 1295 7772
imp 7773 89
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
all 7778
imp 7779 89
imp 7780 104
imp 7769 7781
all 7782
all 7783
all 7784
= 1525 984
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 982 7790
imp 7791 89
= 1525 1000
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 998 7797
imp 7798 89
imp 7799 1436
imp 7800 89
imp 7801 89
imp 7792 7802
imp 7803 89
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
all 7808
imp 7809 89
imp 7799 294
imp 7811 89
imp 7812 89
imp 7792 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 104
imp 7810 7822
all 7823
all 7824
all 7825
all 7826
spec 1454 426 2101
spec 7827 419 7828
spec 7785 244 7829
spec 7746 127 7830
spec 7731 5 7831
spec 7717 0 7832
mp 7704 7833 2101
mp 7693 7834 2101
intro 7835
subst 7623 1 127 2101 2101
mp 7693 7836 7837
mp 1411 4074 7838
intro 7839
mp 7605 2101 7840
intro 7841
mp 4009 7685 7842
intro 7843
dne 7844
intro 7845
gen 7846
intro 7847
mp 7608 2101 7848
imp 1067 7605
all 7850
imp 1412 7851
imp 7851 1412
imp 7853 89
imp 7852 7854
imp 3546 4847
imp 7856 89
imp 7857 89
imp 232 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 192 7626
imp 7626 192
imp 7868 89
imp 7867 7869
imp 7870 89
imp 7866 7871
spec 7872 5 2101
mp 1347 7873 2101
mp 7853 2101 2101
intro 7875
intro 7876
mp 7855 7874 7877
intro 7878
dne 7879
imp 1041 7624
spec 7881 1 2101
mp 1246 7882 4566
intro 7883
gen 7884
mp 7851 7880 7885
mp 1412 4516 7886
imp 1362 7577
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
spec 7606 112 2101
mp 4598 7896 4600
subst 4881 1 0 2101 2101
mp 7895 7897 7898
intro 7899
mp 192 7887 7900
subst 192 59 17 4510 7901
intro 7902
mp 7609 7849 7903
intro 7904
intro 7905
mp 1392 2101 4613
intro 7907
dne 7908
mp 1390 7906 7909
intro 7910
mp 1389 2101 2101
intro 7912
intro 7913
mp 1392 2101 7914
intro 7915
dne 7916
mp 1389 7911 7917
intro 7918
mp 1393 2101 2101
intro 7920
intro 7921
mp 1395 2101 7922
intro 7923
dne 7924
mp 1393 7919 7925
intro 7926
mp 1347 2101 2101
intro 7928
intro 7929
mp 1395 2101 7930
intro 7931
dne 7932
mp 1347 7927 7933
intro 7934
mp 1396 7935 2101
mp 7612 2101 7936
intro 7937
gen 7938
mp 1398 2101 7939
intro 7940
dne 7941
mp 7593 2101 7942
intro 7943
gen 7944
mp 1401 7559 7945
intro 7946
dne 7947
intro 7948
gen 7949
intro 7950
gen 7951
mp 7107 7250 7952
gen 7953
gen 7954
gen 7955
mp 1506 7096 7956
intro 7957
= 0 59
= 0 1
imp 7960 89
imp 476 7961
spec 189 0 2101
spec 7962 59 7963
= 353 148
imp 7965 89
all 7966
imp 7967 89
imp 476 7968
imp 669 7969
spec 483 5 2101
spec 7970 1 7971
= 0 5
imp 7973 89
= 2 17
imp 7975 89
all 7976
imp 7977 89
imp 7961 476
imp 97 7979
spec 210 0 2101
spec 7980 5 7981
spec 97 5 2101
mp 7978 7982 7983
refl 0
law 7985
subst 191 0 5 2101 7986
mp 1411 2101 7987
intro 7988
mp 7974 7984 7989
mp 472 7972 7990
spec 7980 1 7981
mp 97 7992 3343
subst 191 0 1 2101 7986
mp 191 2101 7994
intro 7995
mp 7961 7993 7996
mp 476 7991 7997
mp 480 7964 7998
= 1 69
subst 8000 59 0 2101 6204
mp 7959 7999 8001
intro 8002
intro 8003
intro 8004
gen 8005
gen 8006
mp 1459 7958 8007
intro 8008
imp 288 6025
imp 8010 89
imp 8011 89
imp 4873 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
+ 112 127
= 8020 17
imp 8021 89
+ 17 127
= 8023 112
imp 8022 8024
+ 112 244
= 8026 17
imp 8027 89
+ 17 244
= 8029 112
imp 8028 8030
+ 127 419
= 8032 112
imp 8033 89
+ 112 419
= 8035 127
imp 8034 8036
= 113 127
imp 130 8038
imp 8039 5871
imp 8037 8040
= 651 127
imp 8042 89
+ 127 5
= 8044 244
imp 8043 8045
= 4550 127
imp 8047 89
= 128 244
imp 8048 8049
imp 8050 104
imp 8046 8051
all 8052
+ 419 5
= 8054 17
imp 8055 89
= 18 419
imp 8056 8057
= 4555 17
imp 8059 89
= 25 419
imp 8060 8061
imp 8062 104
imp 8058 8063
all 8064
all 8065
spec 1428 112 2101
spec 8066 17 8067
spec 8053 244 8068
spec 8041 127 8069
mp 8031 8070 2101
+ 127 244
= 8072 1
imp 8073 89
= 6040 127
imp 8074 8075
= 837 275
imp 8077 89
all 8078
imp 8079 89
+ 280 112
= 262 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8080 8086
imp 8087 89
= 169 1171
imp 8089 89
all 8090
imp 8091 89
+ 1176 17
= 924 8093
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
imp 8092 8098
imp 8099 89
imp 1184 104
imp 8100 8101
= 169 1085
imp 8103 89
all 8104
imp 8105 89
+ 1090 17
= 907 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8106 8112
imp 8113 89
imp 1098 104
imp 8114 8115
all 8116
= 7 2416
imp 8118 89
all 8119
imp 8120 89
+ 2421 5
= 914 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8121 8127
imp 8128 89
imp 8129 104
imp 2429 8130
all 8131
all 8132
= 1286 246
imp 8134 89
all 8135
imp 8136 89
imp 8137 89
imp 243 8138
imp 8139 89
= 1286 789
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
imp 788 8145
imp 8146 89
imp 8147 104
imp 8140 8148
all 8149
all 8150
all 8151
spec 802 255 2101
spec 8152 272 8153
spec 8133 426 8154
spec 8117 1 8155
spec 8102 17 8156
mp 288 8157 2101
mp 8088 8158 2101
imp 6041 89
imp 8160 6038
= 735 4860
imp 8162 89
all 8163
imp 8164 89
+ 4865 127
= 262 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
= 837 3264
imp 8174 89
all 8175
imp 8176 89
+ 3269 112
= 924 8178
imp 8179 89
all 8180
imp 8181 89
imp 8182 89
imp 8177 8183
imp 8184 89
imp 3277 4184
imp 8185 8186
= 7 5293
imp 8188 89
all 8189
imp 8190 89
+ 5298 5
= 907 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8191 8197
imp 8198 89
imp 8199 104
imp 5306 8200
all 8201
spec 8133 419 8154
spec 8202 5 8203
spec 8187 112 8204
mp 4873 8205 2101
mp 8173 8206 2101
subst 8161 5 112 8207 2101
subst 8076 1 17 8159 8208
mp 8025 8071 8209
intro 8210
mp 6024 2101 2101
intro 8212
intro 8213
mp 8010 2101 8214
intro 8215
dne 8216
mp 6024 8211 8217
intro 8218
mp 288 2101 2101
intro 8220
intro 8221
mp 8010 2101 8222
intro 8223
dne 8224
mp 288 8219 8225
intro 8226
mp 8011 2101 2101
intro 8228
intro 8229
mp 8013 2101 8230
intro 8231
dne 8232
mp 8011 8227 8233
intro 8234
mp 4873 2101 2101
intro 8236
intro 8237
mp 8013 2101 8238
intro 8239
dne 8240
mp 4873 8235 8241
intro 8242
mp 8014 8243 2101
mp 5870 2101 8244
intro 8245
gen 8246
mp 8016 2101 8247
intro 8248
dne 8249
mp 5869 2101 8250
intro 8251
gen 8252
mp 8019 2101 8253
intro 8254
dne 8255
intro 8256
mp 1435 2101 2101
intro 8258
intro 8259
mp 1437 2101 8260
intro 8261
dne 8262
mp 1435 8257 8263
intro 8264
mp 1007 2101 2101
intro 8266
intro 8267
mp 1437 2101 8268
intro 8269
dne 8270
mp 1007 8265 8271
intro 8272
mp 1438 2101 2101
intro 8274
intro 8275
mp 1440 2101 8276
intro 8277
dne 8278
mp 1438 8273 8279
intro 8280
mp 991 2101 2101
intro 8282
intro 8283
mp 1440 2101 8284
intro 8285
dne 8286
mp 991 8281 8287
intro 8288
mp 1441 8289 2101
mp 5277 2101 8290
intro 8291
gen 8292
mp 1443 2101 8293
intro 8294
dne 8295
mp 37 2101 8296
intro 8297
gen 8298
mp 1446 2101 8299
intro 8300
dne 8301
intro 8302
intro 8303
gen 8304
gen 8305
gen 8306
gen 8307
gen 8308
gen 8309
mp 1455 8009 8310
intro 8311
= 18 25
= 1433 13
= 112 5
imp 8314 8315
all 8316
spec 46 5 2101
spec 8317 1 8318
spec 44 17 8319
+ 112 17
= 8321 1
= 1 135
refl 25
law 8324
subst 8323 25 112 2101 8325
subst 8322 112 25 8326 2101
mp 8313 8320 8327
intro 8328
mp 115 2101 2101
mp 564 8329 8330
mp 104 2101 8331
intro 8332
= 17 112
= 135 1
= 8044 1
subst 8336 17 112 2101 2101
= 135 13
subst 8338 17 112 2101 8325
subst 8335 113 112 8337 8339
mp 564 8329 8340
intro 8341
imp 8038 89
all 8343
imp 8344 89
imp 556 6055
imp 807 8346
spec 214 17 2101
spec 8347 112 8348
spec 8343 5 2101
mp 1421 8350 2101
intro 8351
mp 8345 8349 8352
spec 130 1 2101
mp 114 8354 2101
intro 8355
mp 132 8353 8356
mp 8334 8342 8357
mp 104 2101 8358
intro 8359
mp 115 8333 8360
intro 8361
dne 8362
intro 8363
mp 1420 2101 2101
mp 1421 8364 8365
mp 104 2101 8366
intro 8367
= 135 113
spec 44 112 8319
= 133 1
= 1 8044
refl 113
law 8373
subst 8372 113 17 2101 8374
subst 8371 17 113 8375 2101
mp 8369 8370 8376
intro 8377
subst 8335 112 17 2101 2101
= 8044 13
subst 8380 112 17 2101 8374
subst 8336 25 17 8379 8381
mp 114 8378 8382
intro 8383
= 4550 5
imp 8385 89
all 8386
imp 8387 89
imp 4060 5949
imp 8388 8389
spec 214 112 2101
spec 8390 17 8391
spec 130 5 2101
mp 1419 8393 2101
intro 8394
mp 132 8392 8395
spec 8343 1 2101
mp 564 8397 2101
intro 8398
mp 8345 8396 8399
mp 5277 8384 8400
intro 8401
mp 564 8402 8330
mp 104 2101 8403
intro 8404
mp 104 2101 8377
intro 8406
mp 115 8405 8407
intro 8408
dne 8409
mp 104 2101 8410
intro 8411
mp 1420 8368 8412
intro 8413
dne 8414
intro 8415
intro 8416
gen 8417
gen 8418
gen 8419
gen 8420
mp 1429 8312 8421
intro 8422
subst 3352 1 0 2101 3450
mul0 5
law 8425
subst 4511 0 1 8424 8426
mp 1409 2101 8427
intro 8428
intro 8429
gen 8430
gen 8431
mp 1418 8423 8432
intro 8433
= 64 0
= 1 17
refl 5
law 8437
subst 8436 5 0 2101 8438
spec 49 1 2101
subst 8435 0 5 8439 8440
mp 1409 2101 8441
intro 8442
intro 8443
gen 8444
gen 8445
mp 1415 8434 8446
intro 8447
imp 4893 89
imp 4973 5316
imp 8450 89
imp 8451 89
imp 4953 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 4973 6376
imp 8461 89
imp 8462 89
imp 6360 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
spec 1247 112 2101
mp 4598 8471 4600
imp 5314 6404
imp 8473 89
imp 8474 89
imp 5291 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 5488 6522
imp 8484 89
imp 8485 89
imp 5465 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 6545 5280
imp 8495 89
imp 8496 89
imp 232 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
all 8503
imp 8504 89
imp 5314 6558
imp 8506 89
imp 8507 89
imp 8505 8508
imp 8509 89
imp 8510 89
all 8511
imp 8512 89
spec 8492 5 2101
spec 8511 1 2101
imp 4147 6597
imp 8516 89
imp 8517 89
imp 6589 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 2668 8526
all 8527
imp 8528 89
imp 6582 8529
imp 8530 89
imp 8531 89
imp 6575 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
spec 4951 112 2101
imp 1322 6666
imp 8539 89
imp 8540 89
imp 6650 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
imp 1279 8549
all 8550
imp 8551 89
imp 6360 8552
imp 8553 89
imp 8554 89
imp 6635 8555
imp 8556 89
spec 8535 17 2101
imp 4147 6704
imp 8559 89
imp 8560 89
imp 1474 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 5346 8569
spec 8570 1 2101
mp 4913 8571 6738
intro 8572
gen 8573
mp 8551 6688 8574
intro 8575
mp 8554 6687 8576
intro 8577
mp 8557 8558 8578
intro 8579
mp 8537 8538 8580
intro 8581
mp 4953 2101 8582
mp 4973 2101 2101
mp 5315 8584 6858
intro 8585
mp 8451 8583 8586
intro 8587
mp 8454 8515 8588
intro 8589
mp 8513 8514 8590
intro 8591
intro 8592
mp 8461 2101 6870
intro 8594
dne 8595
mp 6375 8593 8596
intro 8597
intro 8584
intro 8599
mp 8461 2101 8600
intro 8601
dne 8602
mp 4973 8598 8603
intro 8604
mp 8462 2101 2101
intro 8606
intro 8607
mp 8464 2101 8608
intro 8609
dne 8610
mp 8462 8605 8611
intro 8612
mp 8464 2101 6892
intro 8614
dne 8615
mp 6360 8613 8616
intro 8617
mp 8465 8618 2101
mp 8494 2101 8619
intro 8620
gen 8621
mp 8467 2101 8622
intro 8623
dne 8624
mp 8483 2101 8625
intro 8626
gen 8627
mp 8470 8472 8628
intro 8629
dne 8630
intro 8631
mp 1248 2101 2101
intro 8633
intro 8634
mp 1250 2101 8635
intro 8636
dne 8637
mp 1248 8632 8638
intro 8639
mp 1250 2101 6922
intro 8641
dne 8642
mp 1242 8640 8643
intro 8644
mp 1251 2101 2101
intro 8646
intro 8647
mp 1253 2101 8648
intro 8649
dne 8650
mp 1251 8645 8651
intro 8652
mp 1253 2101 6938
intro 8654
dne 8655
mp 232 8653 8656
intro 8657
mp 1254 8658 2101
mp 8460 2101 8659
intro 8660
gen 8661
mp 1256 2101 8662
intro 8663
dne 8664
mp 8449 2101 8665
intro 8666
gen 8667
mp 1259 2101 8668
intro 8669
dne 8670
intro 8671
gen 8672
gen 8673
gen 8674
gen 8675
gen 8676
mp 1408 8448 8677
intro 8678
mp 1208 2101 2101
intro 8680
intro 8681
mp 1210 2101 8682
intro 8683
dne 8684
mp 1208 7048 8685
intro 8686
mp 1210 2101 7059
intro 8688
dne 8689
mp 1153 8687 8690
intro 8691
mp 1211 2101 2101
intro 8693
intro 8694
mp 1213 2101 8695
intro 8696
dne 8697
mp 1211 8692 8698
intro 8699
mp 1213 2101 6938
intro 8701
dne 8702
mp 232 8700 8703
intro 8704
mp 1214 8705 2101
mp 6965 2101 8706
intro 8707
gen 8708
mp 1216 2101 8709
intro 8710
dne 8711
mp 6964 2101 8712
intro 8713
gen 8714
mp 1219 2101 8715
intro 8716
dne 8717
intro 8718
gen 8719
gen 8720
gen 8721
gen 8722
mp 1226 8679 8723
intro 8724
imp 1260 89
all 8726
imp 8727 89
imp 1137 8728
all 8729
imp 1220 89
all 8731
imp 8732 89
ind 1137
spec 8731 51 2101
imp 236 3299
all 8736
imp 8737 89
imp 232 8738
imp 8739 89
imp 8740 89
imp 232 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
= 907 264
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 261 8754
imp 8755 89
= 907 281
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 279 8761
imp 8762 89
imp 8763 294
imp 8764 89
imp 8765 89
imp 8756 8766
imp 8767 89
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 324
imp 8775 89
imp 8776 89
imp 253 8777
imp 8778 89
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 236 8785
all 8786
imp 8787 89
imp 232 8788
imp 8789 89
imp 8790 89
imp 232 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
all 8799
spec 351 17 2101
spec 8800 5 8801
spec 8749 1 8802
mp 349 8735 8803
intro 8804
mp 8733 8734 8805
imp 4698 89
all 8807
imp 8808 89
imp 1018 89
all 8810
= 169 2122
imp 8812 89
all 8813
imp 8814 89
+ 2127 17
= 255 8816
imp 8817 89
all 8818
imp 8819 89
imp 8820 89
imp 8815 8821
imp 8822 89
imp 8823 1381
imp 8824 89
imp 8825 89
all 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
* 418 255
s 8835
= 169 8836
imp 8837 89
all 8838
imp 8839 89
* 1 8836
+ 8841 17
= 262 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8840 8847
imp 8848 89
imp 2178 294
imp 8850 89
imp 8851 89
imp 8849 8852
imp 8853 89
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
all 8861
imp 8862 89
all 8863
= 924 428
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 425 8869
imp 8870 89
= 924 443
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 441 8876
imp 8877 89
imp 8878 294
imp 8879 89
imp 8880 89
imp 8871 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
all 8892
all 8893
spec 467 127 2101
spec 8894 112 8895
spec 8864 17 8896
spec 8834 5 8897
imp 4927 89
all 8899
imp 8900 89
spec 8899 59 2101
= 4014 1262
imp 8903 89
all 8904
imp 8905 89
+ 1267 244
= 17 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8906 8912
imp 8913 89
imp 8914 1336
imp 8915 89
imp 8916 89
imp 232 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
* 244 112
s 8926
+ 8927 1
= 8928 4896
imp 8929 89
all 8930
imp 8931 89
+ 4901 8926
= 17 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8932 8938
imp 8939 89
imp 8940 4916
imp 8941 89
imp 8942 89
imp 232 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
imp 1389 8951
imp 8925 8952
= 1021 5329
imp 8954 89
all 8955
imp 8956 89
+ 5334 1019
= 17 8958
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
imp 8957 8963
imp 8964 89
imp 8965 5349
imp 8966 89
imp 8967 89
imp 232 8968
imp 8969 89
imp 8970 89
all 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 4881 8976
imp 4858 8977
all 8978
imp 906 4243
all 8980
imp 8981 89
imp 902 8982
imp 8983 89
imp 8984 89
imp 232 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 1041 4243
all 8994
imp 8995 89
imp 1037 8996
imp 8997 89
imp 8998 89
imp 232 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 1195 9007
imp 8993 9008
all 9009
all 9010
* 925 1621
s 9012
= 7 9013
imp 9014 89
all 9015
imp 9016 89
* 1 9013
+ 9018 5
= 1707 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9017 9024
imp 9025 89
imp 9026 294
imp 9027 89
imp 9028 89
imp 2363 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
imp 9037 324
imp 9038 89
imp 9039 89
imp 253 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 906 9048
all 9049
imp 9050 89
imp 902 9051
imp 9052 89
imp 9053 89
imp 232 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
= 7 5015
imp 9063 89
all 9064
imp 9065 89
+ 5020 5
= 907 9067
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
imp 9066 9072
imp 9073 89
imp 9074 294
imp 9075 89
imp 9076 89
imp 1082 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
imp 9082 89
all 9083
imp 9084 89
imp 1041 9048
all 9086
imp 9087 89
imp 1037 9088
imp 9089 89
imp 9090 89
imp 232 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
imp 9085 9099
imp 9062 9100
all 9101
all 9102
all 9103
= 1714 916
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 913 9109
imp 9110 89
= 1714 933
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
imp 931 9116
imp 9117 89
imp 9118 294
imp 9119 89
imp 9120 89
imp 9111 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 324
imp 9130 89
imp 9131 89
imp 253 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 906 9140
all 9141
imp 9142 89
imp 902 9143
imp 9144 89
imp 9145 89
imp 232 9146
imp 9147 89
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
= 914 984
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 982 9159
imp 9160 89
= 914 1000
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 998 9166
imp 9167 89
imp 9168 294
imp 9169 89
imp 9170 89
imp 9161 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 1041 9140
all 9180
imp 9181 89
imp 1037 9182
imp 9183 89
imp 9184 89
imp 232 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
all 9191
imp 9192 89
imp 9179 9193
imp 9154 9194
all 9195
all 9196
all 9197
all 9198
spec 1062 244 2101
spec 9199 127 9200
spec 9104 112 9201
spec 9011 17 9202
spec 8979 5 9203
spec 8953 1 9204
mp 976 9205 2101
mp 1018 9206 2101
mp 1055 8902 9207
intro 9208
mp 8901 2101 9209
intro 9210
gen 9211
mp 8811 8898 9212
intro 9213
dne 9214
mp 8809 2101 9215
intro 9216
gen 9217
mp 1136 2101 9218
intro 9219
dne 9220
intro 9221
gen 9222
mp 8730 8806 9223
gen 9224
gen 9225
gen 9226
mp 1141 8725 9227
intro 9228
* 244 127
s 9230
+ 9231 1
= 9232 4896
imp 9233 89
all 9234
imp 9235 89
+ 4901 9230
= 17 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 9236 9242
imp 9243 89
imp 9244 4916
imp 9245 89
imp 9246 89
imp 232 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
* 419 244
s 9256
+ 9257 1
= 9258 5329
imp 9259 89
all 9260
imp 9261 89
+ 5334 9256
= 17 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
imp 9270 5349
imp 9271 89
imp 9272 89
imp 232 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
= 169 1169
imp 9282 89
all 9283
imp 9284 89
= 7 573
imp 9286 89
all 9287
imp 9288 89
* 1 573
+ 9290 5
= 419 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9289 9296
imp 9297 89
imp 9298 400
imp 9285 9299
all 9300
all 9301
imp 9302 89
imp 9270 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
imp 9308 89
all 9309
= 169 1083
imp 9311 89
all 9312
imp 9313 89
imp 702 400
imp 9314 9315
all 9316
all 9317
imp 9318 89
imp 5376 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
= 255 863
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 861 9332
imp 9333 89
imp 9334 400
imp 855 9335
all 9336
all 9337
imp 9338 89
imp 851 9339
imp 9340 89
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
all 9345
imp 9346 89
all 9347
all 9348
spec 886 5 2101
spec 9349 1 9350
spec 884 418 9351
spec 9327 541 9352
* 426 419
s 9354
+ 9355 1
= 9356 5363
imp 9357 89
all 9358
imp 9359 89
+ 5368 9354
= 17 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9360 9366
imp 9367 89
imp 9368 5383
imp 9369 89
imp 9370 89
imp 232 9371
imp 9372 89
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
all 9377
imp 9378 89
* 272 426
s 9380
+ 9381 1
s 1169
* 9383 5
s 9384
= 9382 9385
imp 9386 89
all 9387
imp 9388 89
* 1 9385
+ 9390 9380
= 17 9391
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9389 9396
imp 9397 89
= 7 1083
imp 9399 89
all 9400
imp 9401 89
imp 9402 4321
all 9403
imp 9404 89
imp 9398 9405
imp 9406 89
imp 9407 89
imp 232 9408
imp 9409 89
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
= 112 225
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 223 9421
imp 9422 89
= 112 9361
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9360 9428
imp 9429 89
= 419 316
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 314 9435
imp 9436 89
imp 9437 89
imp 4232 9438
imp 9439 89
imp 9440 89
imp 7028 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
imp 9446 89
all 9447
imp 9448 89
imp 5380 9449
all 9450
imp 9451 89
imp 9430 9452
imp 9453 89
imp 9454 89
imp 9423 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
spec 9414 5 2101
spec 9458 1 2101
= 353 1363
imp 9463 89
all 9464
imp 9465 89
= 353 273
imp 9467 89
all 9468
imp 9469 89
* 51 127
s 9471
= 7 9472
imp 9473 89
all 9474
imp 9475 89
* 1 9472
+ 9477 5
= 244 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9476 9483
imp 9484 89
imp 9485 6992
imp 9470 9486
spec 9301 0 2101
spec 9487 51 9488
spec 357 419 2101
mp 9466 9489 9490
mp 6635 9491 2101
mp 232 2101 9492
mp 9270 2101 2101
= 1 426
imp 9495 89
imp 4147 6666
imp 9497 89
imp 9498 89
imp 6650 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
all 9505
imp 4232 6704
imp 9507 89
imp 9508 89
imp 1474 9509
imp 9510 89
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 2779 9517
spec 9518 1 2101
mp 2668 9519 2101
* 418 244
s 9521
= 169 9522
imp 9523 89
all 9524
imp 9525 89
* 1 9522
+ 9527 17
= 419 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9526 9533
imp 9534 89
= 169 6111
imp 9536 89
all 9537
imp 9538 89
+ 6116 17
= 1621 9540
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 9539 9545
imp 9546 89
imp 9547 4224
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
* 1227 244
s 9556
= 307 9557
imp 9558 89
all 9559
imp 9560 89
* 1 9557
+ 9562 69
= 419 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9561 9568
imp 9569 89
imp 9570 89
imp 9555 9571
imp 9572 89
imp 9573 89
imp 9535 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
all 9580
imp 9581 89
= 169 437
imp 9583 89
all 9584
imp 9585 89
+ 442 17
= 426 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
* 1363 1621
s 9595
= 169 9596
imp 9597 89
all 9598
imp 9599 89
* 1 9596
+ 9601 17
= 1707 9602
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
imp 9600 9607
imp 9608 89
imp 9609 4302
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
* 1022 419
s 9618
= 307 9619
imp 9620 89
all 9621
imp 9622 89
* 1 9619
+ 9624 69
= 426 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 9623 9630
imp 9631 89
imp 9632 89
imp 9617 9633
imp 9634 89
imp 9635 89
imp 9594 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
= 837 9522
imp 9645 89
all 9646
imp 9647 89
+ 9527 112
= 419 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9648 9654
imp 9655 89
s 148
+ 9657 1
= 9658 9557
imp 9659 89
all 9660
imp 9661 89
+ 9562 148
= 419 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9662 9668
imp 9669 89
imp 9670 89
imp 9555 9671
imp 9672 89
imp 9673 89
imp 9656 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
spec 9642 5 2101
spec 9677 1 2101
= 837 1083
imp 9682 89
all 9683
imp 9684 89
= 735 925
imp 9686 89
all 9687
imp 9688 89
* 418 426
s 9690
= 7 9691
imp 9692 89
all 9693
imp 9694 89
* 1 9691
+ 9696 5
= 272 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9695 9702
imp 9703 89
= 7 9522
imp 9705 89
all 9706
imp 9707 89
+ 9527 5
= 419 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
imp 9704 9716
imp 9689 9717
= 169 1296
imp 9719 89
all 9720
imp 9721 89
* 168 272
s 9723
= 7 9724
imp 9725 89
all 9726
imp 9727 89
* 1 9724
+ 9729 5
= 255 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
imp 9728 9735
imp 9736 89
imp 9737 702
imp 9722 9738
all 9739
spec 9740 17 2101
spec 9718 5 9741
mp 9685 9742 2101
mp 6650 9743 2101
mp 253 2101 9744
mp 4147 2101 2101
+ 308 1
= 9747 1083
imp 9748 89
all 9749
imp 9750 89
+ 1227 1
= 9752 925
imp 9753 89
all 9754
imp 9755 89
* 1227 426
s 9757
= 7 9758
imp 9759 89
all 9760
imp 9761 89
* 1 9758
+ 9763 5
= 272 9764
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
imp 9762 9769
imp 9770 89
= 7 9557
imp 9772 89
all 9773
imp 9774 89
+ 9562 5
= 419 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 9775 9781
imp 9782 89
imp 9771 9783
imp 9756 9784
spec 9740 168 2101
spec 9785 59 9786
= 837 262
imp 9788 89
all 9789
imp 9790 89
= 735 5
imp 9792 89
all 9793
imp 9794 89
= 9752 6
imp 9796 89
all 9797
imp 9798 89
imp 9795 9799
spec 175 168 2101
spec 9800 255 9801
mp 9791 9802 2101
mp 9751 9787 9803
mp 6665 9804 2101
mp 323 9746 9805
intro 9806
mp 4149 9745 9807
intro 9808
mp 4152 9681 9809
intro 9810
mp 9679 9680 9811
intro 9812
intro 9813
mp 6665 2101 2101
intro 9815
intro 9816
mp 9497 2101 9817
intro 9818
dne 9819
mp 6665 9814 9820
intro 9821
intro 9746
intro 9823
mp 9497 2101 9824
intro 9825
dne 9826
mp 4147 9822 9827
intro 9828
mp 9498 2101 2101
intro 9830
intro 9831
mp 9500 2101 9832
intro 9833
dne 9834
mp 9498 9829 9835
intro 9836
mp 6650 2101 2101
intro 9838
intro 9839
mp 9500 2101 9840
intro 9841
dne 9842
mp 6650 9837 9843
intro 9844
mp 9501 9845 2101
mp 9644 2101 9846
intro 9847
gen 9848
mp 9503 2101 9849
intro 9850
dne 9851
mp 9582 2101 9852
intro 9853
gen 9854
mp 9506 9520 9855
intro 9856
dne 9857
intro 9858
= 8 272
imp 9860 89
all 9861
imp 9862 89
spec 209 426 4061
spec 498 426 4063
mp 5346 9865 2101
mp 9863 9864 9866
mp 9496 9867 2101
mp 2668 9859 9868
mp 4158 2101 9869
intro 9870
= 169 576
imp 9872 89
all 9873
imp 9874 89
* 1 576
+ 9876 17
= 419 9877
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 9875 9882
imp 9883 89
* 308 244
s 9885
= 307 9886
imp 9887 89
all 9888
imp 9889 89
* 1 9886
+ 9891 69
= 419 9892
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
imp 9890 9897
imp 9898 89
imp 9899 89
imp 4232 9900
imp 9901 89
imp 9902 89
imp 9884 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
subst 3352 1 426 2101 3450
+ 273 1
* 1169 112
s 9914
= 9913 9915
imp 9916 89
all 9917
imp 9918 89
* 1 9915
+ 9920 272
= 127 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 9919 9926
imp 9927 89
* 272 5
s 9929
+ 9930 1
* 9383 112
s 9932
= 9931 9933
imp 9934 89
all 9935
imp 9936 89
* 1 9933
+ 9938 9929
= 127 9939
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
imp 9937 9944
imp 9945 89
imp 9946 89
imp 6091 9947
imp 9948 89
imp 9949 89
imp 9928 9950
imp 9951 89
imp 9952 89
all 9953
imp 9954 89
* 1083 127
s 9956
= 169 9957
imp 9958 89
all 9959
imp 9960 89
* 1 9957
+ 9962 17
= 244 9963
imp 9964 89
all 9965
imp 9966 89
imp 9967 89
imp 9961 9968
imp 9969 89
* 1296 1286
s 9971
= 169 9972
imp 9973 89
all 9974
imp 9975 89
* 1 9972
+ 9977 17
= 1525 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 9976 9983
imp 9984 89
imp 9985 4139
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
all 9991
imp 9992 89
s 1083
* 9994 127
s 9995
= 307 9996
imp 9997 89
all 9998
imp 9999 89
* 1 9996
+ 10001 69
= 244 10002
imp 10003 89
all 10004
imp 10005 89
imp 10006 89
imp 10000 10007
imp 10008 89
imp 10009 89
imp 9993 10010
imp 10011 89
imp 10012 89
imp 9970 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
spec 10019 419 2101
* 273 17
s 10021
= 5902 10022
imp 10023 89
all 10024
imp 10025 89
* 1 10022
+ 10027 426
= 112 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10026 10033
imp 10034 89
+ 5 426
= 10036 1
imp 10037 89
+ 1 426
= 10039 5
imp 10038 10040
imp 10041 89
imp 940 10042
imp 10043 89
imp 10044 89
imp 5480 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
* 5361 17
s 10054
= 9356 10055
imp 10056 89
all 10057
imp 10058 89
* 1 10055
+ 10060 9354
= 112 10061
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 10059 10066
imp 10067 89
imp 10068 89
imp 10053 10069
imp 10070 89
imp 10071 89
imp 10035 10072
imp 10073 89
spec 9953 244 2101
* 273 127
s 10076
= 5902 10077
imp 10078 89
all 10079
imp 10080 89
* 1 10077
+ 10082 426
= 244 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10081 10088
imp 10089 89
= 9913 273
imp 10091 89
all 10092
imp 10093 89
+ 1169 1
= 10095 1169
imp 10096 89
all 10097
imp 10098 89
* 1169 244
s 10100
= 7 10101
imp 10102 89
all 10103
imp 10104 89
* 1 10101
+ 10106 5
= 419 10107
imp 10108 89
all 10109
imp 10110 89
imp 10111 89
imp 10105 10112
imp 10113 89
= 7 9915
imp 10115 89
all 10116
imp 10117 89
+ 9920 5
= 127 10119
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
imp 10118 10124
imp 10125 89
imp 10114 10126
imp 10099 10127
= 244 815
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
imp 813 10133
imp 10134 89
imp 702 10135
imp 9314 10136
all 10137
spec 10138 426 2101
spec 10128 419 10139
spec 92 1363 2101
mp 10094 10140 10141
mp 10090 10142 2101
mp 10035 2101 10143
mp 10053 2101 2101
mp 10068 10145 2101
intro 10146
mp 10071 10144 10147
intro 10148
mp 10074 10075 10149
intro 10150
mp 9955 10020 10151
intro 10152
subst 9911 426 1 9912 10153
mp 4158 2101 10154
intro 10155
mp 9496 9871 10156
intro 10157
dne 10158
intro 10159
gen 10160
mp 5348 9494 10161
intro 10162
mp 9272 9493 10163
intro 10164
mp 9275 9462 10165
intro 10166
mp 9460 9461 10167
intro 10168
intro 10169
mp 9302 2101 2101
intro 10171
intro 10172
mp 9304 2101 10173
intro 10174
dne 10175
mp 9302 10170 10176
intro 10177
intro 9494
intro 10179
mp 9304 2101 10180
intro 10181
dne 10182
mp 9270 10178 10183
intro 10184
mp 9305 10185 2101
mp 9416 2101 10186
intro 10187
gen 10188
mp 9307 2101 10189
intro 10190
dne 10191
mp 9379 2101 10192
intro 10193
gen 10194
mp 9310 9353 10195
intro 10196
dne 10197
intro 10198
mp 964 2101 2101
intro 10200
intro 10201
mp 966 2101 10202
intro 10203
dne 10204
mp 964 10199 10205
intro 10206
mp 902 2101 2101
intro 10208
intro 10209
mp 966 2101 10210
intro 10211
dne 10212
mp 902 10207 10213
intro 10214
mp 967 2101 2101
intro 10216
intro 10217
mp 969 2101 10218
intro 10219
dne 10220
mp 967 10215 10221
intro 10222
mp 969 2101 6938
intro 10224
dne 10225
mp 232 10223 10226
intro 10227
mp 970 10228 2101
mp 9281 2101 10229
intro 10230
gen 10231
mp 972 2101 10232
intro 10233
dne 10234
mp 9255 2101 10235
intro 10236
gen 10237
mp 975 2101 10238
intro 10239
dne 10240
intro 10241
intro 10242
gen 10243
gen 10244
gen 10245
gen 10246
gen 10247
gen 10248
mp 1063 9229 10249
intro 10250
imp 556 515
imp 476 10252
all 10253
+ 244 17
+ 10255 1
= 10256 5
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 10254 10261
imp 10262 89
imp 10263 89
imp 476 10264
imp 10265 89
imp 10266 89
all 10267
+ 419 112
+ 10269 1
= 10270 5
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 518 10275
imp 10276 89
imp 10277 89
imp 476 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
spec 528 113 2101
spec 10283 5 10284
= 169 426
imp 10286 89
all 10287
imp 10288 89
imp 9737 400
imp 10289 10290
all 10291
all 10292
imp 10293 89
imp 902 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 870 822
imp 855 10303
all 10304
all 10305
imp 10306 89
all 10307
imp 4060 515
imp 476 10309
all 10310
imp 9737 822
imp 10289 10312
all 10313
all 10314
imp 10315 89
all 10316
imp 10317 89
imp 4559 10318
imp 10311 10319
imp 476 10320
= 6718 5
imp 10322 89
all 10323
imp 10324 89
* 168 255
s 10326
= 7 10327
imp 10328 89
all 10329
imp 10330 89
* 1 10327
+ 10332 5
= 262 10333
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 10331 10338
imp 10339 89
imp 10340 822
imp 687 10341
all 10342
all 10343
imp 10344 89
all 10345
imp 10346 89
imp 10325 10347
imp 518 10348
imp 476 10349
all 10350
= 924 695
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 693 10356
imp 10357 89
imp 10358 822
imp 687 10359
all 10360
all 10361
imp 10362 89
all 10363
imp 10364 89
imp 6731 10365
imp 518 10366
imp 476 10367
all 10368
all 10369
spec 835 127 2101
spec 10370 112 10371
spec 10351 17 10372
spec 10321 1 10373
mp 476 10374 2101
mp 10254 10375 2101
= 4550 10255
imp 10377 89
all 10378
imp 10379 89
= 4555 10269
imp 10381 89
all 10382
imp 10383 89
imp 10274 4559
imp 10384 10385
= 6718 17
imp 10387 89
all 10388
imp 10389 89
imp 108 10325
imp 10390 10391
all 10392
spec 125 127 2101
spec 10393 8044 10394
spec 10386 1 10395
= 8044 8044
spec 10378 5 2101
refl 8044
law 10399
mp 10397 10398 10400
intro 10401
mp 10380 10396 10402
mp 10260 10403 2101
mp 8388 10376 10404
imp 10340 400
imp 6726 10406
all 10407
all 10408
imp 10409 89
imp 8914 10410
imp 10411 89
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
all 10416
imp 10417 89
* 254 112
s 10419
= 735 10420
imp 10421 89
all 10422
imp 10423 89
* 1 10420
+ 10425 127
= 5 10426
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 10424 10431
imp 10432 89
= 127 9291
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 9289 10438
imp 10439 89
= 112 9291
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 9289 10445
imp 10446 89
imp 10440 10447
imp 10289 10448
all 10449
all 10450
imp 10451 89
imp 10433 10452
imp 10453 89
imp 10454 89
all 10455
imp 4060 607
imp 476 10457
all 10458
= 8 419
imp 10460 89
all 10461
imp 10462 89
imp 10463 673
imp 476 10464
all 10465
* 992 127
s 10467
= 169 10468
imp 10469 89
all 10470
imp 10471 89
* 1 10468
+ 10473 17
= 5 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10472 10479
imp 10480 89
= 244 695
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 693 10486
imp 10487 89
imp 10488 709
imp 6726 10489
all 10490
all 10491
imp 10492 89
imp 10481 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 511 10498
imp 10466 10499
imp 669 10500
imp 511 560
imp 476 10502
all 10503
= 5 9877
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 9875 10509
imp 10510 89
= 419 863
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 861 10516
imp 10517 89
= 112 863
imp 10519 89
all 10520
imp 10521 89
imp 10522 89
imp 861 10523
imp 10524 89
imp 10518 10525
imp 687 10526
all 10527
all 10528
imp 10529 89
imp 10511 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 556 10535
imp 10504 10536
imp 552 10537
all 10538
spec 725 1 2101
spec 724 5 10540
spec 10539 112 10541
spec 10501 17 10542
mp 472 10543 2101
mp 10459 10544 2101
= 10270 17
imp 10546 89
all 10547
imp 10548 89
= 113 10269
imp 10550 89
all 10551
imp 10552 89
+ 426 127
= 128 10554
imp 10555 89
all 10556
imp 10557 89
+ 10554 1
= 10559 5
imp 10560 89
all 10561
imp 10562 89
imp 10563 807
imp 10558 10564
= 4550 17
imp 10566 89
all 10567
imp 10568 89
imp 108 8388
imp 10569 10570
all 10571
spec 125 17 2101
spec 10572 10255 10573
spec 10565 5 10574
= 8029 10255
spec 10551 244 2101
= 113 1433
spec 15 17 2101
spec 10578 244 10579
mp 10576 10577 10580
intro 10581
mp 10553 10575 10582
mp 10549 10583 2101
mp 117 10545 10584
= 169 255
imp 10586 89
all 10587
imp 10588 89
* 168 262
s 10590
= 7 10591
imp 10592 89
all 10593
imp 10594 89
* 1 10591
+ 10596 5
= 924 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10595 10602
imp 10603 89
imp 10604 400
imp 10589 10605
all 10606
all 10607
imp 10608 89
imp 2664 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
spec 10615 1 2101
imp 9737 10447
imp 10289 10619
all 10620
all 10621
imp 10622 89
imp 10433 10623
imp 10624 89
spec 10413 17 2101
mp 10433 2101 2101
= 837 272
imp 10628 89
all 10629
imp 10630 89
= 244 6828
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 6827 10636
imp 10637 89
= 127 6828
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 6827 10643
imp 10644 89
imp 10638 10645
imp 10631 10646
= 244 863
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 861 10652
imp 10653 89
imp 10518 10654
imp 10589 10655
all 10656
spec 10657 5 2101
spec 10647 1 10658
mp 10289 10659 2101
= 7 2153
imp 10661 89
all 10662
imp 10663 89
+ 2158 5
= 262 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
imp 10672 10638
imp 10631 10673
imp 10604 10518
imp 10589 10675
all 10676
spec 10677 5 2101
spec 10674 1 10678
mp 10289 10679 2101
mp 9737 10680 2101
mp 10440 10660 10681
intro 10682
intro 10683
gen 10684
gen 10685
mp 10622 10627 10686
intro 10687
mp 10625 10626 10688
intro 10689
mp 10415 10618 10690
intro 10691
intro 10692
mp 10451 2101 2101
intro 10694
intro 10695
mp 10453 2101 10696
intro 10697
dne 10698
mp 10451 10693 10699
intro 10700
intro 10627
intro 10702
mp 10453 2101 10703
intro 10704
dne 10705
mp 10433 10701 10706
intro 10707
mp 10454 10708 2101
mp 10617 2101 10709
intro 10710
gen 10711
mp 10456 10585 10712
intro 10713
dne 10714
mp 10418 2101 10715
intro 10716
gen 10717
mp 10308 10405 10718
intro 10719
dne 10720
intro 10721
mp 10260 2101 2101
intro 10723
intro 10724
mp 10262 2101 10725
intro 10726
dne 10727
mp 10260 10722 10728
intro 10729
mp 10254 2101 2101
intro 10731
intro 10732
mp 10262 2101 10733
intro 10734
dne 10735
mp 10254 10730 10736
intro 10737
mp 10263 2101 2101
intro 10739
intro 10740
mp 10265 2101 10741
intro 10742
dne 10743
mp 10263 10738 10744
intro 10745
mp 476 2101 2101
intro 10747
intro 10748
mp 10265 2101 10749
intro 10750
dne 10751
mp 476 10746 10752
intro 10753
mp 10266 10754 2101
mp 10302 2101 10755
intro 10756
gen 10757
mp 10268 10285 10758
intro 10759
dne 10760
gen 10761
gen 10762
gen 10763
gen 10764
mp 887 10251 10765
intro 10766
= 169 127
imp 10768 89
all 10769
imp 10770 89
imp 870 10447
imp 10771 10772
all 10773
all 10774
imp 10775 89
all 10776
imp 10777 89
imp 511 10778
all 10779
= 25 17
imp 10781 89
all 10782
imp 10783 89
spec 10779 5 2101
spec 92 5 2101
mp 10784 10785 10786
intro 10787
= 169 418
imp 10789 89
all 10790
imp 10791 89
imp 10792 10772
all 10793
all 10794
imp 10795 89
all 10796
imp 10797 89
imp 614 10798
imp 10779 10799
all 10800
imp 3329 823
all 10802
all 10803
imp 10804 89
all 10805
imp 10806 89
imp 7978 10807
ind 10779
= 0 393
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 382 10814
imp 10815 89
imp 9298 10816
imp 3329 10817
all 10818
all 10819
spec 10805 0 2101
= 169 17
imp 10822 89
all 10823
imp 10824 89
spec 181 5 2101
= 837 0
imp 10827 89
all 10828
imp 10829 89
imp 97 3335
imp 10830 10831
= 735 17
imp 10833 89
all 10834
imp 10835 89
imp 108 9795
imp 10836 10837
all 10838
spec 125 6 2101
spec 10839 0 10840
spec 10832 5 10841
mp 3329 10842 2101
mp 7978 10843 7983
mp 10825 10826 10844
intro 10845
dne 10846
intro 10847
intro 10848
gen 10849
gen 10850
mp 10820 10821 10851
intro 10852
intro 10853
mp 10808 10809 10854
mp 511 2101 2101
= 169 254
imp 10857 89
all 10858
imp 10859 89
imp 9737 709
imp 10860 10861
all 10862
all 10863
imp 10864 89
all 10865
imp 10866 89
imp 6835 89
all 10868
imp 870 89
all 10870
imp 10871 89
= 255 393
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
imp 382 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
all 10882
spec 410 244 2101
spec 10883 127 10884
spec 10872 5 10885
= 169 992
imp 10887 89
all 10888
imp 10889 89
imp 10340 10525
imp 10890 10891
all 10892
all 10893
imp 10894 89
all 10895
imp 10896 89
= 5 9528
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 9526 10902
imp 10903 89
imp 10654 10525
imp 855 10905
all 10906
all 10907
imp 10908 89
imp 10904 10909
imp 10910 89
imp 10911 89
all 10912
= 353 244
imp 10914 89
all 10915
imp 10916 89
= 59 419
imp 10918 89
all 10919
imp 10920 89
imp 4060 10921
imp 476 10922
all 10923
= 5 9587
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 9586 10929
imp 10930 89
= 419 9730
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 9728 10936
imp 10937 89
= 112 9730
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 9728 10943
imp 10944 89
imp 10938 10945
imp 10289 10946
all 10947
all 10948
imp 10949 89
imp 10931 10950
imp 10951 89
imp 10952 89
all 10953
imp 10954 89
imp 4060 10955
imp 10924 10956
imp 10917 10957
= 353 419
imp 10959 89
all 10960
imp 10961 89
= 59 426
imp 10963 89
all 10964
imp 10965 89
imp 511 10966
imp 476 10967
all 10968
= 5 1467
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 1465 10974
imp 10975 89
= 426 10333
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10331 10981
imp 10982 89
= 112 10333
imp 10984 89
all 10985
imp 10986 89
imp 10987 89
imp 10331 10988
imp 10989 89
imp 10983 10990
imp 687 10991
all 10992
all 10993
imp 10994 89
imp 10976 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
imp 10463 11000
imp 10969 11001
imp 10962 11002
all 11003
= 272 695
imp 11005 89
all 11006
imp 11007 89
imp 11008 89
imp 693 11009
imp 11010 89
imp 11011 709
imp 687 11012
all 11013
all 11014
imp 11015 89
imp 683 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 511 11021
imp 676 11022
imp 669 11023
all 11024
all 11025
spec 725 5 2101
spec 11026 112 11027
spec 11004 17 11028
spec 10958 1 11029
mp 552 11030 2101
= 8 426
imp 11032 89
all 11033
imp 11034 89
imp 11035 10921
imp 476 11036
spec 11037 1 2101
mp 476 11038 2101
= 128 419
imp 11040 89
all 11041
imp 11042 89
= 25 244
imp 11044 89
all 11045
imp 11046 89
imp 8388 108
imp 11047 11048
spec 125 1 2101
spec 124 112 11050
spec 11049 244 11051
mp 556 11052 2101
mp 11043 11053 2101
mp 10463 11039 11054
intro 11055
intro 11056
gen 11057
mp 563 11031 11058
= 6718 127
imp 11060 89
all 11061
imp 11062 89
= 25 272
imp 11064 89
all 11065
imp 11066 89
imp 6731 108
imp 11067 11068
spec 124 419 11050
spec 11069 112 11070
imp 9704 9863
= 8 255
imp 11073 89
all 11074
imp 11075 89
imp 9737 11076
all 11077
= 262 393
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 382 11083
imp 11084 89
= 8 262
imp 11086 89
all 11087
imp 11088 89
imp 11085 11089
all 11090
all 11091
spec 730 419 2101
spec 11092 244 11093
spec 11078 17 11094
spec 11072 1 11095
mp 6835 11096 2101
mp 11035 11071 11097
mp 11063 11098 2101
mp 556 11059 11099
= 169 1363
imp 11101 89
all 11102
imp 11103 89
imp 10604 10945
imp 11104 11105
all 11106
all 11107
imp 11108 89
all 11109
imp 11110 89
spec 11109 1 2101
= 5 244
imp 11113 89
= 837 426
imp 11115 89
all 11116
imp 11117 89
= 7 7561
imp 11119 89
all 11120
imp 11121 89
+ 7566 5
= 419 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11122 11128
imp 11129 89
= 127 11123
imp 11131 89
all 11132
imp 11133 89
imp 11134 89
imp 11122 11135
imp 11136 89
imp 11130 11137
imp 11118 11138
= 244 10333
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 10331 11144
imp 11145 89
imp 10983 11146
imp 6726 11147
all 11148
spec 11149 5 2101
spec 11139 1 11150
mp 855 11151 2101
= 7 2198
imp 11153 89
all 11154
imp 11155 89
+ 2203 5
= 924 11157
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
imp 11156 11162
imp 11163 89
imp 11164 11130
imp 11118 11165
* 168 924
s 11167
= 7 11168
imp 11169 89
all 11170
imp 11171 89
* 1 11168
+ 11173 5
= 907 11174
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 11172 11179
imp 11180 89
imp 11181 10983
imp 6726 11182
all 11183
spec 11184 5 2101
spec 11166 1 11185
mp 855 11186 2101
mp 10340 11187 2101
mp 10654 11152 11188
intro 11189
imp 8061 89
all 11191
imp 11192 89
imp 4184 89
imp 11194 3335
imp 121 11195
spec 210 5 2101
spec 11196 244 11197
= 837 6
imp 11199 89
all 11200
imp 11201 89
imp 11202 121
spec 499 5 2101
spec 11203 244 11204
mp 10890 11205 2101
mp 11193 11198 11206
mp 11114 11207 2101
mp 855 11190 11208
mp 10525 2101 11209
intro 11210
* 6 272
s 11212
= 169 11213
imp 11214 89
all 11215
imp 11216 89
* 1 11213
+ 11218 17
= 127 11219
imp 11220 89
all 11221
imp 11222 89
imp 11223 89
imp 11217 11224
imp 11225 89
subst 8436 5 244 2101 8438
* 992 255
s 11228
= 7 11229
imp 11230 89
all 11231
imp 11232 89
* 1 11229
+ 11234 5
= 262 11235
imp 11236 89
all 11237
imp 11238 89
imp 11239 89
imp 11233 11240
imp 11241 89
= 127 1371
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 1369 11247
imp 11248 89
= 735 11229
imp 11250 89
all 11251
imp 11252 89
+ 11234 127
= 262 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11253 11259
imp 11260 89
* 1363 262
s 11262
= 4014 11263
imp 11264 89
all 11265
imp 11266 89
* 1 11263
+ 11268 244
= 924 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11267 11274
imp 11275 89
= 7 11263
imp 11277 89
all 11278
imp 11279 89
+ 11268 5
= 924 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 11288 5949
imp 11276 11289
= 169 1895
imp 11291 89
all 11292
imp 11293 89
+ 1900 17
= 907 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
imp 1908 104
imp 11302 11303
all 11304
spec 8133 244 8154
spec 11305 112 11306
spec 11290 1 11307
mp 11261 11308 2101
mp 11242 11309 2101
subst 11249 112 1 11310 2101
intro 11311
* 6 262
s 11313
= 169 11314
imp 11315 89
all 11316
imp 11317 89
* 1 11314
+ 11319 17
= 924 11320
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
imp 11318 11325
imp 11326 89
= 1 419
refl 244
law 11329
subst 11328 244 5 11227 11330
subst 11327 5 244 11331 2101
mp 11242 11312 11332
subst 11226 244 5 11227 11333
mp 10525 2101 11334
intro 11335
mp 11114 11211 11336
intro 11337
dne 11338
intro 11339
intro 11340
gen 11341
gen 11342
mp 10894 11112 11343
intro 11344
intro 11345
mp 10908 2101 2101
intro 11347
intro 11348
mp 10910 2101 11349
intro 11350
dne 11351
mp 10908 11346 11352
intro 11353
mp 10904 2101 2101
intro 11355
intro 11356
mp 10910 2101 11357
intro 11358
dne 11359
mp 10904 11354 11360
intro 11361
mp 10911 11362 2101
mp 11111 2101 11363
intro 11364
gen 11365
mp 10913 11100 11366
intro 11367
dne 11368
mp 10897 2101 11369
intro 11370
gen 11371
mp 10869 10886 11372
intro 11373
dne 11374
mp 10867 2101 11375
intro 11376
gen 11377
mp 10777 10856 11378
intro 11379
dne 11380
intro 11381
= 25 168
imp 11383 89
all 11384
imp 11385 89
imp 186 108
imp 11386 11387
spec 124 193 11050
spec 11388 17 11389
spec 102 1 2101
mp 102 11390 11391
mp 614 11392 2101
mp 511 11382 11393
intro 11394
intro 11395
gen 11396
mp 10801 10855 11397
mp 10780 10788 11398
intro 11399
intro 11400
intro 11401
gen 11402
gen 11403
gen 11404
gen 11405
mp 836 10767 11406
intro 11407
+ 646 5
= 11409 244
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
imp 788 11414
imp 11415 89
+ 646 17
= 11417 244
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 243 11422
imp 11423 89
* 9522 1
+ 11425 112
= 11426 419
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 9648 11431
imp 11432 89
+ 11425 5
= 11434 419
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 9708 11439
imp 11440 89
imp 11441 4184
imp 11433 11442
* 437 1
+ 11444 17
= 11445 426
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 9586 11450
imp 11451 89
+ 11444 5
= 11453 426
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 441 11458
imp 11459 89
imp 11460 104
imp 11452 11461
all 11462
= 759 272
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
imp 758 11468
imp 11469 89
= 364 272
imp 11471 89
all 11472
imp 11473 89
imp 11474 89
imp 362 11475
imp 11476 89
imp 11477 104
imp 11470 11478
all 11479
all 11480
spec 778 127 2101
spec 11481 377 11482
spec 11463 5 11483
spec 11443 1 11484
imp 9716 11441
* 689 1
+ 11487 5
= 11488 426
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 693 11493
imp 11494 89
imp 702 11495
all 11496
= 272 393
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 382 11502
imp 11503 89
= 384 272
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 382 11509
imp 11510 89
imp 11504 11511
all 11512
all 11513
spec 783 127 2101
spec 11514 112 11515
spec 11497 17 11516
spec 11486 5 11517
mp 253 11518 2101
mp 11424 11485 11519
spec 11486 1 11517
mp 796 11521 2101
mp 11416 11520 11522
intro 11523
intro 11524
gen 11525
gen 11526
gen 11527
gen 11528
gen 11529
mp 803 11408 11530
intro 11531
mp 382 2101 2101
intro 11533
intro 11534
mp 399 2101 11535
intro 11536
dne 11537
mp 382 2101 11538
mp 397 2101 2101
intro 11540
intro 11541
mp 399 2101 11542
intro 11543
dne 11544
spec 11419 1 2101
* 239 5
+ 11547 17
= 11548 1
subst 5873 127 393 2101 5875
= 11548 42
= 646 245
spec 66 378 2101
spec 11552 1 11553
refl 384
law 11555
subst 11551 383 392 11554 11556
subst 11549 393 127 11550 11557
mp 385 11546 11558
intro 11559
mp 11421 2101 11560
intro 11561
gen 11562
mp 396 11545 11563
intro 11564
dne 11565
mp 388 11539 11566
intro 11567
intro 11568
gen 11569
gen 11570
gen 11571
gen 11572
mp 784 11532 11573
intro 11574
imp 745 89
all 11576
+ 740 17
= 741 11578
= 6022 1433
imp 11580 5869
= 6040 13
= 244 5
imp 11582 11583
all 11584
spec 46 112 2101
spec 11585 17 11586
spec 11581 740 11587
* 254 17
+ 11589 127
= 11590 1
* 254 1
+ 11592 112
+ 11589 112
= 11593 11594
imp 511 4184
imp 121 11596
spec 214 5 2101
spec 11597 1 11598
= 837 254
imp 11600 89
all 11601
imp 11602 89
= 735 992
imp 11604 89
all 11605
imp 11606 89
+ 888 112
= 11608 419
+ 11592 127
= 11610 419
imp 11611 204
imp 11609 11612
imp 11607 11613
= 4014 1363
imp 11615 89
all 11616
imp 11617 89
+ 1261 127
= 11619 426
* 992 1
+ 11621 244
= 11622 426
imp 11623 204
imp 11620 11624
imp 11618 11625
all 11626
= 2649 273
imp 11628 89
all 11629
imp 11630 89
+ 2650 244
= 11632 272
* 1363 1
+ 11634 17
= 11635 272
imp 11636 204
imp 11633 11637
imp 11631 11638
all 11639
all 11640
= 735 1169
imp 11642 89
all 11643
imp 11644 89
+ 2761 112
= 11646 255
* 273 1
+ 11648 17
= 11649 255
imp 11650 204
imp 11647 11651
imp 11645 11652
all 11653
all 11654
all 11655
= 741 262
= 744 262
imp 11658 204
imp 11657 11659
imp 739 11660
all 11661
all 11662
all 11663
all 11664
spec 753 244 2101
spec 11665 127 11666
spec 11656 17 11667
spec 11641 112 11668
spec 11627 1 11669
spec 11614 5 11670
mp 11603 11671 2101
mp 745 11672 2101
mp 742 11673 2101
mp 108 11599 11674
= 4014 992
imp 11676 89
all 11677
imp 11678 89
= 11590 419
= 11593 419
imp 11681 511
imp 11680 11682
imp 11679 11683
= 2649 1363
imp 11685 89
all 11686
imp 11687 89
+ 1261 244
= 11689 426
+ 11621 127
= 11691 426
imp 11692 204
imp 11690 11693
imp 11688 11694
all 11695
= 5902 273
imp 11697 89
all 11698
imp 11699 89
+ 2650 419
= 11701 272
imp 11702 11637
imp 11700 11703
all 11704
all 11705
spec 11656 112 11667
spec 11706 17 11707
spec 11696 5 11708
spec 11684 1 11709
mp 739 11710 2101
mp 742 11711 2101
mp 745 11712 2101
mp 204 11675 11713
subst 8436 5 1 11714 8438
subst 3352 1 5 11715 3450
refl 11578
law 11717
subst 11595 5 1 11716 11718
= 1 11608
refl 744
law 11721
subst 11720 744 244 2101 11722
subst 5871 744 11578 11719 11723
subst 11591 244 11578 11724 2101
mp 11579 11588 11725
mp 5277 2101 11726
intro 11727
gen 11728
mp 11577 2101 11729
intro 11730
dne 11731
mp 37 2101 11732
intro 11733
gen 11734
mp 762 2101 11735
intro 11736
dne 11737
intro 11738
mp 770 2101 2101
intro 11740
intro 11741
mp 772 2101 11742
intro 11743
dne 11744
mp 770 11739 11745
intro 11746
mp 362 2101 2101
intro 11748
intro 11749
mp 772 2101 11750
intro 11751
dne 11752
mp 362 11747 11753
intro 11754
mp 773 11755 2101
intro 11756
mp 763 2101 2101
intro 11758
intro 11759
mp 765 2101 11760
intro 11761
dne 11762
mp 763 11757 11763
intro 11764
mp 758 2101 2101
intro 11766
intro 11767
mp 765 2101 11768
intro 11769
dne 11770
mp 758 11765 11771
intro 11772
mp 766 11773 2101
intro 11774
intro 11775
gen 11776
gen 11777
gen 11778
gen 11779
mp 779 11575 11780
intro 11781
s 11590
+ 11783 1
= 11784 11590
imp 11785 89
all 11786
imp 11787 89
spec 181 741 2101
+ 11608 1
= 11790 11590
imp 11791 89
all 11792
imp 11793 89
= 11784 11608
imp 11795 89
all 11796
imp 11797 89
+ 6346 244
s 11799
+ 11800 1
* 992 17
+ 11802 127
= 11801 11803
imp 11804 89
all 11805
imp 11806 89
+ 11803 1
= 11808 5
imp 11809 89
all 11810
imp 11811 89
= 11801 5
imp 11813 89
all 11814
imp 11815 89
imp 11812 11816
imp 11807 11817
* 1363 127
+ 11819 419
s 11820
+ 11821 1
= 11822 17
imp 11823 89
all 11824
imp 11825 89
= 11822 5
imp 11827 89
all 11828
imp 11829 89
imp 108 11830
imp 11826 11831
all 11832
s 741
spec 125 11834 2101
spec 11833 744 11835
spec 11818 741 11836
+ 11589 254
+ 11838 1
= 11839 11608
imp 11840 89
all 11841
imp 11842 89
= 11784 11838
imp 11844 89
all 11845
imp 11846 89
+ 6346 992
= 11801 11848
imp 11849 89
all 11850
imp 11851 89
+ 11848 1
= 11853 5
imp 11854 89
all 11855
imp 11856 89
imp 11857 11816
imp 11852 11858
+ 740 418
spec 11833 11860 11835
spec 11859 744 11861
+ 11589 418
+ 11863 1
= 11864 11838
imp 11865 89
all 11866
imp 11867 89
= 11784 11863
imp 11869 89
all 11870
imp 11871 89
+ 6346 254
= 11801 11873
imp 11874 89
all 11875
imp 11876 89
+ 11873 1
= 11878 5
imp 11879 89
all 11880
imp 11881 89
imp 11882 11816
imp 11877 11883
+ 740 237
spec 11833 11885 11835
spec 11884 11860 11886
= 11834 11885
= 11783 1
imp 11889 11816
spec 110 11834 2101
spec 11890 11885 11891
= 1 11863
addS 740 112
law 11894
refl 11885
law 11896
subst 11893 11885 11834 11895 11897
mp 11888 11892 11898
mp 11872 11887 11899
+ 11589 1
= 11901 11589
imp 11902 89
all 11903
imp 11904 89
+ 6346 1
= 11906 6346
imp 11907 89
all 11908
imp 11909 89
= 4014 5
imp 11911 89
all 11912
imp 11913 89
+ 6346 5
= 11878 11915
imp 11916 89
all 11917
imp 11918 89
imp 11914 11919
imp 11910 11920
+ 11819 1
= 11922 11819
imp 11923 89
all 11924
imp 11925 89
+ 11819 17
+ 11927 1
+ 11819 5
= 11928 11929
imp 11930 89
all 11931
imp 11932 89
imp 108 11933
imp 11926 11934
all 11935
* 273 244
+ 11937 1
= 11938 112
imp 11939 89
all 11940
imp 11941 89
+ 11937 17
+ 11943 1
= 11944 135
imp 11945 89
all 11946
imp 11947 89
imp 108 11948
imp 11942 11949
all 11950
all 11951
spec 144 740 2101
spec 11952 740 11953
spec 11936 237 11954
spec 11921 418 11955
spec 92 740 2101
mp 11905 11956 11957
mp 739 11958 2101
mp 11868 11900 11959
mp 11847 11862 11960
+ 888 1
= 11962 11608
imp 11963 89
all 11964
imp 11965 89
= 11839 888
imp 11967 89
all 11968
imp 11969 89
= 11853 11802
imp 11971 89
all 11972
imp 11973 89
+ 11802 1
= 11975 5
imp 11976 89
all 11977
imp 11978 89
imp 11979 11857
imp 11974 11980
+ 11819 1363
+ 11982 1
= 11983 17
imp 11984 89
all 11985
imp 11986 89
= 11983 5
imp 11988 89
all 11989
imp 11990 89
imp 108 11991
imp 11987 11992
all 11993
spec 125 11860 2101
spec 11994 743 11995
spec 11981 744 11996
* 254 168
+ 11998 1
= 11999 888
imp 12000 89
all 12001
imp 12002 89
= 11839 11998
imp 12004 89
all 12005
imp 12006 89
* 992 237
= 11853 12008
imp 12009 89
all 12010
imp 12011 89
+ 12008 1
= 12013 5
imp 12014 89
all 12015
imp 12016 89
imp 12017 11857
imp 12012 12018
* 418 6
spec 11994 12020 11995
spec 12019 743 12021
= 11860 12020
= 11838 1
imp 12024 11857
spec 110 11860 2101
spec 12025 12020 12026
= 1 11998
mulS 418 5
law 12029
refl 12020
law 12031
subst 12028 12020 11860 12030 12032
mp 12023 12027 12033
mp 12007 12022 12034
= 4014 254
imp 12036 89
all 12037
imp 12038 89
= 2649 992
imp 12040 89
all 12041
imp 12042 89
= 12013 1261
imp 12044 89
all 12045
imp 12046 89
imp 3335 12047
imp 12043 12048
= 5902 1363
imp 12050 89
all 12051
imp 12052 89
* 1363 17
+ 12054 1
= 12055 2650
imp 12056 89
all 12057
imp 12058 89
imp 108 12059
imp 12053 12060
all 12061
= 9913 112
imp 12063 89
all 12064
imp 12065 89
+ 10021 1
= 12067 148
imp 12068 89
all 12069
imp 12070 89
imp 108 12071
imp 12066 12072
all 12073
all 12074
spec 157 418 2101
spec 12075 418 12076
spec 12062 6 12077
spec 12049 1 12078
spec 92 418 2101
mp 12039 12079 12080
mp 186 12081 2101
mp 12003 12035 12082
mp 11970 11997 12083
= 744 744
spec 11964 17 2101
mp 12085 12086 11722
intro 12087
mp 11966 12084 12088
mp 11843 11961 12089
mp 11798 11837 12090
= 744 741
= 11608 1
imp 12093 11812
spec 110 744 2101
spec 12094 741 12095
= 1 11590
refl 741
law 12098
subst 12097 741 244 2101 12099
subst 12093 244 741 12100 2101
mp 12092 12096 12101
mp 11794 12091 12102
mp 11788 11789 12103
intro 12104
imp 204 89
spec 733 1 2101
spec 732 5 12107
mp 12106 12108 2101
mp 186 12105 12109
intro 12110
dne 12111
intro 12112
intro 12113
intro 12114
gen 12115
gen 12116
gen 12117
gen 12118
gen 12119
gen 12120
mp 754 11782 12121
intro 12122
imp 3352 89
spec 209 5 4061
imp 519 511
spec 206 5 2101
spec 12126 1 12127
mp 200 12128 2101
mp 204 12125 12129
imp 4184 121
spec 110 5 2101
spec 12131 1 12132
subst 3352 1 5 2101 3450
mp 104 12133 12134
mp 108 2101 12135
intro 12136
mp 12124 12130 12137
intro 12138
gen 12139
gen 12140
mp 734 12123 12141
intro 12142
+ 5 392
= 12144 127
spec 11045 392 2101
* 5 239
+ 17 12147
= 12148 1
= 25 42
spec 15 5 2101
spec 12150 392 12151
subst 12149 393 127 11550 12152
mp 12145 12146 12153
intro 12154
mp 11047 2101 12155
intro 12156
gen 12157
mp 396 11545 12158
intro 12159
dne 12160
intro 12161
gen 12162
gen 12163
gen 12164
gen 12165
mp 731 12143 12166
intro 12167
* 6 244
s 12169
* 12170 1
* 9522 17
s 12172
= 12171 12173
imp 12174 89
all 12175
imp 12176 89
imp 1893 12177
all 12178
imp 12179 89
all 12180
imp 204 560
imp 476 12182
all 12183
* 6 419
s 12185
* 12186 1
* 6637 17
s 12188
= 12187 12189
imp 12190 89
all 12191
imp 12192 89
imp 614 12193
all 12194
imp 12195 89
all 12196
imp 12197 89
imp 12184 12198
imp 552 12199
spec 631 17 2101
spec 12200 5 12201
mp 669 12202 2101
mp 676 12203 2101
= 5 9649
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 9648 12209
imp 12210 89
imp 870 10525
imp 855 12212
all 12213
all 12214
imp 12215 89
imp 12211 12216
imp 12217 89
imp 12218 89
all 12219
imp 12220 89
s 11547
* 238 244
+ 12223 17
* 12222 12224
+ 244 12225
= 12226 246
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
imp 243 12231
imp 12232 89
* 437 112
s 12234
* 436 426
+ 12236 127
* 12235 12237
+ 426 12238
= 12239 695
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 693 12244
imp 12245 89
imp 702 12246
imp 687 12247
all 12248
all 12249
imp 12250 89
imp 12233 12251
imp 12252 89
s 383
* 377 127
+ 12255 5
* 12254 12256
+ 127 12257
spec 12219 12258 2101
= 25 238
imp 12260 89
all 12261
imp 12262 89
imp 121 11202
spec 175 5 2101
spec 12264 377 12265
= 128 238
imp 12267 89
all 12268
imp 12269 89
= 25 127
imp 12271 89
all 12272
imp 12273 89
= 113 244
imp 12275 89
all 12276
imp 12277 89
imp 8388 121
imp 12278 12279
= 128 17
imp 12281 89
all 12282
imp 12283 89
imp 108 807
imp 12284 12285
all 12286
spec 125 5 2101
spec 12287 112 12288
spec 12280 377 12289
mp 12274 12290 2101
+ 9471 1
= 12292 238
imp 12293 89
all 12294
imp 12295 89
= 128 9471
imp 12297 89
all 12298
imp 12299 89
* 51 244
= 4550 12301
imp 12302 89
all 12303
imp 12304 89
+ 12301 1
= 12306 5
imp 12307 89
all 12308
imp 12309 89
imp 12310 8388
imp 12305 12311
all 8060
imp 12313 89
imp 108 4559
imp 12314 12315
all 12316
spec 125 112 2101
spec 12317 6621 12318
spec 12312 377 12319
= 112 6621
imp 5949 8388
spec 110 112 2101
spec 12322 6621 12323
= 1 9471
spec 56 112 2101
refl 6621
law 12327
subst 12325 6621 112 12326 12328
mp 12321 12324 12329
mp 12300 12320 12330
= 128 127
imp 12332 89
all 12333
imp 12334 89
= 353 237
imp 12336 89
all 12337
imp 12338 89
= 353 418
imp 12340 89
all 12341
imp 12342 89
= 12306 740
imp 12344 89
all 12345
imp 12346 89
imp 8388 12347
imp 12343 12348
= 353 254
imp 12350 89
all 12351
imp 12352 89
+ 6966 1
= 12354 888
imp 12355 89
all 12356
imp 12357 89
imp 108 12358
imp 12353 12359
all 12360
= 12354 148
imp 12362 89
all 12363
imp 12364 89
imp 108 12365
imp 669 12366
all 12367
all 12368
spec 157 51 2101
spec 12369 168 12370
spec 12361 112 12371
spec 12349 112 12372
spec 357 17 2101
mp 12339 12373 12374
spec 92 112 2101
mp 12335 12375 12376
mp 12296 12331 12377
mp 12270 12291 12378
mp 12263 12266 12379
mp 243 2101 12380
* 1 12256
+ 12382 127
* 12383 378
+ 12384 5
= 12258 12385
spec 12228 12383 2101
s 646
* 12388 12224
+ 244 12389
* 1 12224
+ 12391 244
* 12392 239
+ 12393 17
= 12390 12394
s 11425
* 9521 419
+ 12397 5
* 12396 12398
+ 419 12399
* 1 12398
+ 12401 419
* 12402 9522
+ 12403 5
= 12400 12404
all 12405
s 11444
* 436 17
+ 12408 5
* 12407 12409
+ 17 12410
* 1 12409
+ 12412 17
* 12413 437
+ 12414 5
= 12411 12415
all 12416
all 12417
spec 644 377 2101
spec 12418 127 12419
spec 12406 5 12420
spec 12395 1 12421
mp 12386 12387 12422
intro 12423
mp 12230 12381 12424
intro 12425
mp 12233 2101 12426
= 11487 12238
imp 12428 89
all 12429
imp 12430 89
* 1461 1
= 12432 5
imp 12433 89
all 12434
imp 12435 89
+ 272 5
= 12437 1467
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 1465 12442
imp 12443 89
imp 12436 12444
imp 1474 12445
+ 12397 112
* 12173 12447
* 2122 1
= 12449 5
imp 12450 89
all 12451
imp 12452 89
+ 255 5
= 12454 8816
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 8815 12459
imp 12460 89
imp 12453 12461
imp 8823 12462
all 12463
* 2153 1
= 12465 5
imp 12466 89
all 12467
imp 12468 89
+ 262 5
= 12470 2159
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 2157 12475
imp 12476 89
imp 12469 12477
imp 2166 12478
all 12479
all 12480
= 924 246
imp 12482 89
all 12483
imp 12484 89
imp 12485 89
imp 243 12486
imp 12487 89
+ 924 5
= 12489 246
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 243 12494
imp 12495 89
imp 650 12496
imp 12488 12497
all 12498
all 12499
all 12500
spec 664 419 2101
spec 12501 244 12502
spec 12481 5 12503
spec 12464 1 12504
spec 12446 12448 12505
mp 702 12506 2101
= 11487 12235
imp 12508 89
all 12509
imp 12510 89
* 994 127
s 12512
= 12432 12513
imp 12514 89
all 12515
imp 12516 89
* 12513 5
= 12432 12518
imp 12519 89
all 12520
imp 12521 89
imp 12517 12522
= 12449 17
imp 12524 89
all 12525
imp 12526 89
= 12449 69
imp 12528 89
all 12529
imp 12530 89
imp 12527 12531
all 12532
spec 496 12170 2101
spec 12533 12173 12534
spec 12523 12447 12535
* 6 426
s 12537
* 12538 1
= 12539 12513
imp 12540 89
all 12541
imp 12542 89
imp 906 12543
spec 12544 5 2101
mp 687 12545 2101
mp 12511 12536 12546
mp 12431 12507 12547
intro 12548
intro 12549
gen 12550
gen 12551
mp 12250 12427 12552
intro 12553
mp 12253 12259 12554
intro 12555
mp 12221 2101 12556
intro 12557
gen 12558
mp 12181 12204 12559
intro 12560
dne 12561
intro 12562
intro 12563
intro 12564
gen 12565
gen 12566
gen 12567
gen 12568
mp 726 12168 12569
intro 12570
mp 243 2101 2101
intro 12572
intro 12573
mp 252 2101 12574
intro 12575
dne 12576
mp 243 2101 12577
mp 250 2101 2101
intro 12579
intro 12580
mp 252 2101 12581
intro 12582
dne 12583
+ 419 17
= 12585 9649
imp 12586 89
all 12587
imp 12588 89
= 11425 17
imp 12590 89
all 12591
+ 426 112
+ 442 127
= 12593 12594
imp 12595 89
all 12596
imp 12597 89
* 8 9522
+ 12599 112
= 12585 12600
spec 12596 8 2101
* 18 437
+ 12603 127
= 1433 12604
* 5 9522
+ 12606 112
refl 419
law 12608
subst 9495 419 12607 2101 12609
* 17 437
+ 12611 127
+ 12612 1
= 12613 12604
* 437 5
= 1 12615
refl 11425
law 12617
subst 12616 11425 17 2101 12618
subst 4507 17 11425 12619 4509
+ 12612 12615
= 12621 1
* 127 244
* 1 12623
* 1 244
* 5 12623
* 5 244
+ 12627 112
+ 12626 12628
+ 5 12629
+ 12625 12630
+ 12624 12631
+ 1 12632
= 1 12604
= 12604 1
+ 12626 12627
+ 5 12636
+ 12625 12637
+ 12624 12638
+ 1 12639
+ 12640 112
* 244 419
* 5 12642
* 5 419
* 17 12642
* 17 419
+ 12645 12646
+ 17 12647
+ 12644 12648
+ 12643 12649
+ 5 12650
+ 12651 127
= 12652 1
+ 12639 112
+ 1 12654
+ 12650 127
+ 5 12656
= 12657 8
= 12656 1
+ 12638 112
+ 12624 12660
+ 12649 127
+ 12643 12662
+ 12643 1
= 12663 12664
= 12662 1
+ 12637 112
+ 12625 12667
+ 12648 127
+ 12644 12669
+ 12644 1
= 12670 12671
= 12669 1
+ 12636 112
+ 5 12674
+ 12647 127
+ 17 12676
= 12677 25
+ 12647 1
+ 12646 1
+ 12645 12680
= 12679 12681
* 419 426
* 112 12683
+ 12684 5
+ 12685 1
+ 12684 8
= 12686 12687
all 12688
spec 23 12626 2101
spec 12689 12627 12690
spec 12682 112 12691
refl 12675
law 12693
subst 12678 12674 12629 12692 12694
+ 12648 1
+ 17 12679
= 12696 12697
+ 112 8
= 159 12699
all 12700
spec 23 5 2101
spec 12701 12636 12702
spec 12698 112 12703
subst 12673 12675 12630 12695 12704
refl 12668
law 12706
subst 12672 12667 12630 12705 12707
+ 12649 1
+ 12644 12696
= 12709 12710
* 17 426
+ 12712 5
+ 12713 1
+ 12712 8
= 12714 12715
all 12716
spec 23 12625 2101
spec 12717 12637 12718
spec 12711 112 12719
subst 12666 12668 12631 12708 12720
refl 12661
law 12722
subst 12665 12660 12631 12721 12723
+ 12650 1
+ 12643 12709
= 12725 12726
* 17 12683
+ 12728 5
+ 12729 1
+ 12728 8
= 12730 12731
all 12732
spec 23 12624 2101
spec 12733 12638 12734
spec 12727 112 12735
subst 12659 12661 12632 12724 12736
refl 12655
law 12738
subst 12658 12654 12632 12737 12739
+ 12651 1
+ 5 12725
= 12741 12742
spec 23 1 2101
spec 22 12639 12744
spec 12743 112 12745
subst 12653 12655 12633 12740 12746
= 12604 6022
= 12603 1
+ 12623 244
+ 51 12750
* 13 12751
+ 12642 419
+ 51 12753
* 289 12754
= 12755 1
+ 12624 12625
+ 1 12757
+ 12758 12637
+ 12643 12644
+ 5 12760
+ 12761 12648
= 12762 1
+ 12757 12637
+ 1 12764
+ 12760 12648
+ 5 12766
= 12767 8
+ 12760 1
+ 12643 12671
= 12769 12770
spec 12733 12625 12734
spec 12771 12637 12772
refl 12765
law 12774
subst 12768 12764 12639 12773 12775
+ 12761 1
+ 5 12769
= 12777 12778
spec 22 12757 12744
spec 12779 12637 12780
subst 12763 12765 12640 12776 12781
* 1 12751
* 5 12751
+ 12783 12784
* 5 12754
* 17 12754
+ 12786 12787
= 12788 1
+ 12758 12784
+ 12761 12787
= 12791 12777
= 12787 1
* 5 51
* 5 12750
+ 12794 12795
* 17 51
* 17 12753
+ 12797 12798
= 12799 1
+ 5 12795
+ 17 12798
= 12802 25
+ 12642 1
* 17 12804
+ 12645 70
= 12805 12806
* 112 8
+ 148 485
= 12808 12809
all 12810
spec 74 5 2101
spec 12811 12623 12812
spec 12807 244 12813
refl 12801
law 12815
subst 12803 12795 12636 12814 12816
+ 1 12798
= 12799 12818
spec 53 5 2101
refl 12796
law 12821
subst 12819 12794 5 12820 12822
subst 12800 12801 12637 12817 12823
* 17 353
+ 12797 70
= 12825 12826
spec 12811 51 12812
spec 12827 12750 12828
subst 12793 12796 12637 12824 12829
refl 12790
law 12831
subst 12792 12784 12637 12830 12832
+ 1 12787
= 12788 12834
= 12786 1
* 1 12750
+ 52 12837
* 5 12753
+ 12794 12839
= 12840 1
+ 1 12837
+ 5 12839
= 12843 8
* 5 12804
+ 12643 59
= 12845 12846
spec 74 1 2101
spec 73 12623 12848
spec 12847 244 12849
refl 12842
law 12851
subst 12844 12837 12757 12850 12852
+ 1 12839
= 12840 12854
spec 53 1 2101
refl 12838
law 12857
subst 12855 52 1 12856 12858
subst 12841 12842 12758 12853 12859
* 5 353
+ 12794 59
= 12861 12862
spec 73 51 12848
spec 12863 12750 12864
subst 12836 12838 12758 12860 12865
refl 12785
law 12867
subst 12835 12783 12758 12866 12868
subst 12789 12790 12759 12833 12869
* 289 1
+ 59 70
= 12871 12872
spec 80 1 2101
spec 79 5 12874
spec 12873 12751 12875
subst 12756 12785 12759 12870 12876
subst 12756 12759 12640 12782 12877
* 13 9522
* 289 437
= 12880 12871
= 437 1
+ 12750 51
+ 12753 51
= 12884 1
+ 51 244
+ 12623 12886
+ 12642 353
+ 51 12804
= 12888 12889
+ 12683 8
+ 12683 1
+ 5 12892
= 12891 12893
all 12894
spec 34 12623 2101
spec 12895 51 12896
spec 12890 244 12897
+ 244 51
+ 12623 12899
+ 419 51
+ 12642 12901
= 12902 12804
+ 1 419
= 4555 12904
spec 15 244 2101
spec 12905 51 12906
refl 12900
law 12908
subst 12903 12899 12886 12907 12909
+ 12753 1
+ 12642 4555
= 12911 12912
+ 12683 5
+ 12914 1
= 12915 12891
all 12916
spec 23 12623 2101
spec 12917 244 12918
spec 12913 51 12919
subst 12885 12900 12887 12910 12920
subst 12885 12887 12751 12898 12921
s 12750
= 1 12884
+ 12750 0
s 12925
+ 12753 0
s 12927
= 12928 193
add0 12750
law 12930
refl 12926
law 12932
subst 12929 12925 12750 12931 12933
addS 12750 0
law 12935
subst 12885 12926 12923 12934 12936
refl 12883
law 12938
subst 12924 12883 12923 12937 12939
= 437 193
= 436 1
+ 51 127
* 12943 244
* 12886 419
= 12945 1
+ 244 12623
spec 12905 12623 12906
+ 12301 12623
* 51 419
+ 12950 12642
+ 1 12642
= 12951 12952
spec 56 244 2101
refl 12949
law 12955
subst 12953 12301 244 12954 12956
* 12886 1
* 244 1
+ 55 12959
= 12958 12960
+ 51 5
* 12962 1
+ 55 59
= 12963 12964
all 12965
spec 80 51 2101
spec 12966 127 12967
spec 12961 244 12968
subst 12946 12949 12947 12957 12969
subst 12946 12947 12750 12948 12970
* 1 419
= 436 12972
= 254 1
+ 127 51
= 4550 6040
spec 15 127 2101
spec 12976 51 12977
= 1 12899
= 12899 1
+ 127 0
s 12981
+ 244 0
s 12983
= 12984 193
add0 127
law 12986
refl 12982
law 12988
subst 12985 12981 127 12987 12989
addS 127 0
law 12991
subst 12980 12982 418 12990 12992
refl 12975
law 12994
subst 12979 12975 418 12993 12995
subst 12974 12975 12943 12978 12996
refl 9521
law 12998
subst 12973 418 12943 12997 12999
subst 12942 12944 12750 12971 13000
refl 9522
law 13002
subst 12941 9521 12750 13001 13003
subst 12882 12923 12883 12940 13004
subst 12882 12883 12751 12922 13005
refl 12879
law 13007
subst 12881 9522 12751 13006 13008
= 12603 442
spec 12150 1 12151
refl 12599
law 13012
subst 13010 8 13 13011 13013
subst 12749 12879 12752 13009 13014
subst 12749 12752 12640 12878 13015
refl 12600
law 13017
subst 12748 12599 12640 13016 13018
subst 12635 12641 12633 12747 13019
subst 12634 12600 12633 13020 13018
+ 12630 12758
+ 12646 127
+ 12645 13023
+ 17 13024
+ 13025 12761
= 13026 1
+ 12625 12629
+ 12624 13028
+ 1 13029
+ 5 13030
+ 12644 13024
+ 12643 13032
+ 5 13033
+ 17 13034
= 13035 1
+ 5 13029
+ 1 13037
+ 17 13033
+ 5 13039
= 13040 8
= 13039 1
+ 5 13028
+ 12624 13043
+ 17 13032
+ 12643 13045
= 13046 12664
+ 17 12671
+ 12644 25
= 13048 13049
+ 5 113
= 12699 13051
all 13052
spec 34 5 2101
spec 13053 12625 13054
spec 13050 12629 13055
refl 13044
law 13057
subst 13047 13043 12631 13056 13058
+ 17 12664
+ 12643 25
= 13060 13061
spec 13053 12624 13054
spec 13062 13028 13063
subst 13042 13044 12632 13059 13064
refl 13038
law 13066
subst 13041 13037 12632 13065 13067
spec 13053 1 13054
spec 32 13029 13069
subst 13036 13038 12633 13068 13070
+ 12629 12758
+ 5 13072
+ 13024 12761
+ 17 13074
= 13075 25
= 13074 1
+ 12625 12628
+ 12624 13078
+ 1 13079
+ 12626 13080
+ 12644 13023
+ 12643 13082
+ 5 13083
+ 12645 13084
= 13085 1
+ 12626 13079
+ 1 13087
+ 12645 13083
+ 5 13089
= 13090 8
= 13089 1
+ 12626 13078
+ 12624 13093
+ 12645 13082
+ 12643 13095
= 13096 12664
+ 12645 12671
+ 12645 1
+ 12644 13099
= 13098 13100
+ 12684 1
+ 5 13102
= 12687 13103
all 13104
spec 34 12626 2101
spec 13105 12625 13106
spec 13101 12628 13107
refl 13094
law 13109
subst 13097 13093 13028 13108 13110
+ 12645 12664
+ 12643 13099
= 13112 13113
spec 13105 12624 13106
spec 13114 13078 13115
subst 13092 13094 13029 13111 13116
refl 13088
law 13118
subst 13091 13087 13029 13117 13119
+ 12645 8
+ 5 13099
= 13121 13122
spec 13105 1 13106
spec 13123 13079 13124
subst 13086 13088 13030 13120 13125
+ 12628 12758
+ 12626 13127
+ 13023 12761
+ 12645 13129
= 13130 13099
= 13129 1
+ 12625 112
+ 12624 13133
+ 1 13134
+ 12627 13135
+ 12644 127
+ 12643 13137
+ 5 13138
+ 12646 13139
= 13140 1
+ 12627 13134
+ 1 13142
+ 12646 13138
+ 5 13144
= 13145 8
= 13144 1
+ 12627 13133
+ 12624 13148
+ 12646 13137
+ 12643 13150
= 13151 12664
+ 12646 12671
+ 12644 12680
= 13153 13154
* 112 426
+ 13156 8
+ 13156 1
+ 5 13158
= 13157 13159
all 13160
spec 34 12627 2101
spec 13161 12625 13162
spec 13155 112 13163
refl 13149
law 13165
subst 13152 13148 13078 13164 13166
+ 12646 12664
+ 12643 12680
= 13168 13169
spec 13161 12624 13162
spec 13170 13133 13171
subst 13147 13149 13079 13167 13172
refl 13143
law 13174
subst 13146 13142 13079 13173 13175
+ 12646 8
+ 5 12680
= 13177 13178
spec 13161 1 13162
spec 13179 13134 13180
subst 13141 13143 13080 13176 13181
+ 112 12758
+ 12627 13183
+ 127 12761
+ 12646 13185
= 13186 12680
= 13185 1
+ 112 12757
+ 1 13189
+ 127 12760
+ 5 13191
= 13192 8
= 13191 1
+ 112 12625
+ 12624 13195
+ 127 12644
+ 12643 13197
= 13198 12664
= 128 6022
spec 15 112 2101
spec 13200 12625 13201
refl 13196
law 13203
subst 13199 13195 13133 13202 13204
+ 127 12664
+ 12643 128
= 13206 13207
+ 244 8
+ 5 4550
= 13209 13210
all 13211
spec 34 112 2101
spec 13212 12624 13213
spec 13208 12625 13214
subst 13194 13196 13134 13205 13215
refl 13190
law 13217
subst 13193 13189 13134 13216 13218
+ 127 8
+ 5 128
= 13220 13221
spec 13212 1 13213
spec 13222 12757 13223
subst 13188 13190 13135 13219 13224
refl 13184
law 13226
subst 13187 13183 13135 13225 13227
+ 13023 1
+ 12646 128
= 13229 13230
+ 13156 5
+ 13232 1
= 13233 13157
all 13234
spec 23 12627 2101
spec 13235 112 13236
spec 13231 12758 13237
subst 13132 13184 13136 13228 13238
subst 13132 13136 13080 13182 13239
refl 13128
law 13241
subst 13131 13127 13080 13240 13242
+ 13024 1
+ 12645 13229
= 13244 13245
spec 12689 12628 12690
spec 13246 12758 13247
subst 13077 13128 13081 13243 13248
subst 13077 13081 13030 13126 13249
refl 13073
law 13251
subst 13076 13072 13030 13250 13252
+ 13025 1
+ 17 13244
= 13254 13255
spec 12701 12629 12702
spec 13256 12758 13257
subst 13027 13073 13031 13253 13258
subst 13027 13031 12633 13071 13259
+ 12630 11425
+ 13025 12615
= 13262 13254
= 12615 1
* 12751 1
* 12754 5
= 13266 1
* 12750 1
+ 55 13268
* 12753 5
+ 218 13270
= 13271 1
+ 1 13268
+ 5 13270
= 13274 8
= 13270 1
* 12623 1
+ 13277 12959
* 12642 5
* 419 5
+ 13279 13280
= 13281 1
+ 12624 12959
+ 12643 13280
= 13284 12664
* 419 1
= 13286 12972
spec 66 244 2101
spec 13287 1 13288
refl 13283
law 13290
subst 13285 12959 12625 13289 13291
+ 1 13280
= 13281 13293
= 13279 1
* 127 12625
* 244 12644
= 13297 1
* 1 127
* 13299 244
* 12627 1
* 5 12959
= 13301 13302
spec 86 1 2101
spec 85 127 13304
spec 13303 244 13305
* 127 1
* 13307 244
* 244 5
* 13309 419
= 13310 12972
= 12959 12625
spec 66 127 2101
spec 13312 1 13313
refl 13308
law 13315
subst 13311 13307 13299 13314 13316
= 1 13310
* 13309 1
* 244 59
= 13319 13320
* 13280 1
* 419 59
= 13322 13323
all 13324
spec 86 127 2101
spec 13325 1 13326
spec 13321 244 13327
subst 13318 13308 13296 13328 13316
subst 13298 13308 13300 13317 13329
subst 13298 13300 12624 13306 13330
* 127 12959
* 244 13280
= 13333 12959
refl 13332
law 13335
subst 13334 12959 12625 13289 13336
* 12642 1
* 244 13286
= 13338 13339
spec 13325 244 13326
spec 13340 1 13341
subst 13295 13332 13296 13337 13342
subst 13295 13296 12624 13331 13343
refl 13278
law 13345
subst 13294 13277 12624 13344 13346
subst 13282 13283 12757 13292 13347
* 12753 1
+ 13338 13286
= 13349 13350
* 12914 1
* 12683 1
+ 13353 59
= 13352 13354
all 13355
spec 80 12623 2101
spec 13356 244 13357
spec 13351 1 13358
subst 13276 13278 12757 13348 13359
refl 13273
law 13361
subst 13275 13268 12757 13360 13362
+ 1 13270
= 13271 13364
spec 56 1 2101
refl 13269
law 13367
subst 13365 55 1 13366 13368
subst 13272 13273 12758 13363 13369
* 12754 1
+ 55 13349
= 13371 13372
spec 12966 12750 12967
spec 13373 1 13374
subst 13267 13269 12758 13370 13375
= 12615 64
subst 13377 9522 12751 13006 12618
subst 13264 13265 12758 13376 13378
refl 13261
law 13380
subst 13263 11425 12758 13379 13381
+ 1 12615
= 12621 13383
= 12612 1
= 12612 6022
= 12611 1
= 12611 70
refl 12606
law 13389
subst 13388 9522 12751 13006 13390
subst 13387 12784 12637 12830 13391
refl 12607
law 13393
subst 13386 12606 12637 13392 13394
subst 13385 12667 12630 12705 13395
+ 12607 11425
refl 13397
law 13398
subst 13384 12607 12630 13396 13399
subst 12622 13261 13022 13382 13400
subst 12622 13022 12633 13260 13401
subst 12622 12633 12600 13021 13402
subst 12614 11425 17 12620 13403
subst 12605 12607 419 12610 13404
mp 12601 12602 13405
intro 13406
mp 12598 2101 13407
intro 13408
gen 13409
mp 12592 2101 13410
intro 13411
dne 13412
mp 12589 2101 13413
intro 13414
gen 13415
mp 249 12584 13416
intro 13417
dne 13418
mp 655 12578 13419
intro 13420
intro 13421
intro 13422
gen 13423
gen 13424
gen 13425
gen 13426
gen 13427
mp 665 12571 13428
intro 13429
+ 1019 17
* 838 13431
+ 112 13432
= 13433 1
* 5 112
* 1 13435
* 17 112
* 1 13437
* 112 112
* 17 13439
* 1 13440
+ 17 13437
+ 5 13442
+ 13441 13443
+ 13438 13444
+ 13436 13445
+ 64 13446
* 5 13431
+ 13448 112
* 13449 418
+ 13450 17
= 1 13451
= 13451 1
+ 13441 13442
+ 13438 13454
+ 13436 13455
+ 64 13456
+ 13457 5
* 5 17
* 17 127
* 5 13460
* 112 127
* 5 13462
* 127 127
* 112 13464
* 5 13465
+ 112 13462
+ 13466 13467
+ 13463 13468
+ 13461 13469
+ 13459 13470
+ 13471 17
= 13472 1
+ 13456 5
+ 64 13474
+ 13470 17
+ 13459 13476
+ 13459 1
= 13477 13478
= 13476 1
+ 13455 5
+ 13436 13481
+ 13469 17
+ 13461 13483
+ 13461 1
= 13484 13485
= 13483 1
+ 13454 5
+ 13438 13488
+ 13468 17
+ 13463 13490
+ 13463 1
= 13491 13492
= 13490 1
+ 13442 5
+ 13441 13495
+ 13467 17
+ 13466 13497
+ 13466 1
= 13498 13499
= 13497 1
+ 5 13437
+ 17 13502
+ 112 25
+ 17 113
= 13504 13505
all 13222
spec 34 17 2101
spec 13507 5 13508
spec 13506 13437 13509
+ 13437 5
+ 17 13511
+ 13462 17
+ 112 13513
= 13514 113
+ 13462 1
+ 1 13462
= 13516 13517
spec 15 13437 2101
spec 13518 5 13519
refl 13512
law 13521
subst 13515 13511 13502 13520 13522
+ 13467 1
+ 112 13516
= 13524 13525
+ 8044 1
= 13527 13220
all 13528
spec 23 17 2101
spec 13529 13437 13530
spec 13526 5 13531
subst 13501 13512 13503 13523 13532
subst 13501 13503 13443 13510 13533
refl 13496
law 13535
subst 13500 13495 13443 13534 13536
+ 13468 1
+ 13466 13524
= 13538 13539
* 244 244
* 127 13541
* 17 13542
+ 13543 5
+ 13544 1
+ 13543 8
= 13545 13546
all 13547
spec 23 13441 2101
spec 13548 13442 13549
spec 13540 5 13550
subst 13494 13496 13444 13537 13551
refl 13489
law 13553
subst 13493 13488 13444 13552 13554
+ 13469 1
+ 13463 13538
= 13556 13557
* 17 12623
+ 13559 5
+ 13560 1
+ 13559 8
= 13561 13562
all 13563
spec 23 13438 2101
spec 13564 13454 13565
spec 13558 5 13566
subst 13487 13489 13445 13555 13567
refl 13482
law 13569
subst 13486 13481 13445 13568 13570
+ 13470 1
+ 13461 13556
= 13572 13573
* 112 244
* 17 13575
+ 13576 5
+ 13577 1
+ 13576 8
= 13578 13579
all 13580
spec 23 13436 2101
spec 13581 13455 13582
spec 13574 5 13583
subst 13480 13482 13446 13571 13584
refl 13475
law 13586
subst 13479 13474 13446 13585 13587
+ 13471 1
+ 13459 13572
= 13589 13590
+ 13511 1
+ 13437 8
= 13592 13593
all 13594
spec 23 64 2101
spec 13595 13456 13596
spec 13591 5 13597
subst 13473 13475 13447 13588 13598
= 13451 42
= 13450 1
+ 13438 17
+ 64 13602
+ 51 112
* 13603 13604
+ 13463 112
+ 13459 13606
* 13607 12943
= 13608 1
+ 64 13436
+ 13610 13455
+ 13459 13461
+ 13612 1
+ 13459 13485
= 13613 13614
spec 13595 13436 13596
spec 13615 13455 13616
* 64 13604
* 13602 13604
+ 13618 13619
* 13459 12943
* 13606 12943
+ 13621 13622
= 13623 1
+ 13610 13619
+ 13612 13622
= 13626 13613
= 13622 1
+ 13438 13441
+ 13629 13442
+ 13463 13466
+ 13631 1
+ 13463 13499
= 13632 13633
spec 13564 13441 13565
spec 13634 13442 13635
* 13438 13604
* 17 13604
+ 13637 13638
* 13463 12943
* 112 12943
+ 13640 13641
= 13642 1
+ 13629 13638
+ 13631 13641
= 13645 13632
= 13641 1
+ 12797 13437
* 112 51
+ 13649 13462
= 13650 13517
spec 53 17 2101
refl 13648
law 13653
subst 13651 12797 17 13652 13654
* 112 353
+ 13649 485
= 13656 13657
* 127 8
* 127 5
+ 13660 13307
= 13659 13661
all 13662
spec 74 17 2101
spec 13663 51 13664
spec 13658 112 13665
subst 13647 13648 13442 13655 13666
refl 13644
law 13668
subst 13646 13638 13442 13667 13669
+ 1 13641
= 13642 13671
= 13640 1
* 13438 51
* 13438 112
+ 13674 13675
* 13463 51
* 13463 127
+ 13677 13678
= 13679 1
+ 13438 13675
+ 13463 13678
= 13682 13492
= 13678 1
* 13437 112
* 1 13685
* 13462 127
* 5 13687
= 13688 59
* 13462 1
* 112 13307
= 13690 13691
* 13660 1
* 127 59
= 13693 13694
all 13695
spec 86 17 2101
spec 13696 112 13697
spec 13692 112 13698
refl 13686
law 13700
subst 13689 13685 13440 13699 13701
* 13463 1
* 5 13690
= 13703 13704
spec 85 13437 13304
spec 13705 112 13706
subst 13684 13686 13441 13702 13707
refl 13681
law 13709
subst 13683 13675 13441 13708 13710
+ 1 13678
= 13679 13712
spec 53 13438 2101
refl 13676
law 13715
subst 13713 13674 13438 13714 13716
subst 13680 13681 13629 13711 13717
* 13463 353
+ 13677 13703
= 13719 13720
* 13559 8
* 13559 5
* 13559 1
+ 13723 13724
= 13722 13725
all 13726
spec 74 13438 2101
spec 13727 51 13728
spec 13721 112 13729
subst 13673 13676 13629 13718 13730
refl 13639
law 13732
subst 13672 13637 13629 13731 13733
subst 13643 13644 13630 13670 13734
* 13606 1
+ 13703 485
= 13736 13737
* 13560 1
+ 13724 59
= 13739 13740
all 13741
spec 80 13438 2101
spec 13742 17 13743
spec 13738 13604 13744
subst 13628 13639 13630 13735 13745
subst 13628 13630 13455 13636 13746
refl 13625
law 13748
subst 13627 13619 13455 13747 13749
+ 1 13622
= 13623 13751
= 13621 1
* 64 51
* 64 112
+ 13754 13755
* 13459 51
* 13459 127
+ 13757 13758
= 13759 1
+ 64 13755
+ 13459 13758
= 13762 13478
* 13459 1
* 5 70
= 13764 13765
spec 85 5 13304
spec 13766 112 13767
refl 13761
law 13769
subst 13763 13755 13436 13768 13770
+ 1 13758
= 13759 13772
spec 53 64 2101
refl 13756
law 13775
subst 13773 13754 64 13774 13776
subst 13760 13761 13610 13771 13777
* 13459 353
+ 13757 13764
= 13779 13780
* 13437 8
* 13437 5
* 13437 1
+ 13783 13784
= 13782 13785
all 13786
spec 74 64 2101
spec 13787 51 13788
spec 13781 112 13789
subst 13753 13756 13610 13778 13790
refl 13620
law 13792
subst 13752 13618 13610 13791 13793
subst 13624 13625 13611 13750 13794
* 13607 1
+ 13764 13736
= 13796 13797
* 13511 1
+ 13784 59
= 13799 13800
all 13801
spec 80 64 2101
spec 13802 13602 13803
spec 13798 13604 13804
subst 13609 13620 13611 13795 13805
subst 13609 13611 13457 13617 13806
* 13603 237
* 13607 418
= 13809 13796
= 418 1
+ 112 51
spec 13200 51 13201
= 1 12975
= 12975 1
+ 112 0
s 13816
= 12982 193
add0 112
law 13819
refl 13817
law 13821
subst 13818 13816 112 13820 13822
addS 112 0
law 13824
subst 13815 13817 237 13823 13825
refl 13812
law 13827
subst 13814 13812 237 13826 13828
subst 13811 13812 13604 13813 13829
refl 13808
law 13831
subst 13810 237 13604 13830 13832
* 1 418
= 13450 13834
= 13449 1
+ 64 13438
+ 13837 17
+ 13459 13463
+ 13839 1
+ 13459 13492
= 13840 13841
spec 13595 13438 13596
spec 13842 17 13843
= 13449 1433
= 13448 1
* 1 13502
* 5 25
+ 13459 59
= 13848 13849
spec 73 5 12848
spec 13850 13437 13851
= 13448 59
= 13431 1
= 13431 42
= 13307 13299
spec 66 112 2101
spec 13856 17 13857
refl 634
law 13859
subst 13855 541 13437 13858 13860
subst 13854 13511 13502 13520 13861
refl 637
law 13863
subst 13853 634 13502 13862 13864
subst 13846 13847 13837 13852 13865
refl 638
law 13867
subst 13845 637 13837 13866 13868
subst 13836 13838 13603 13844 13869
refl 639
law 13871
subst 13835 638 13603 13870 13872
subst 13601 13808 13605 13833 13873
subst 13601 13605 13457 13807 13874
refl 640
law 13876
subst 13600 639 13457 13875 13877
subst 13453 13458 13447 13599 13878
subst 13452 640 13447 13879 13877
+ 13441 13502
+ 13438 13881
+ 13436 13882
+ 64 13883
+ 17 13884
+ 17 13462
+ 13466 13886
+ 13463 13887
+ 13461 13888
+ 13459 13889
+ 112 13890
= 13891 1
+ 17 13883
+ 64 13893
+ 112 13889
+ 13459 13895
= 13896 13478
= 13895 1
+ 17 13882
+ 13436 13899
+ 112 13888
+ 13461 13901
= 13902 13485
= 13901 1
+ 17 13881
+ 13438 13905
+ 112 13887
+ 13463 13907
= 13908 13492
= 13907 1
+ 13441 13503
+ 112 13886
+ 13466 13912
= 13913 13499
refl 13911
law 13915
subst 13914 13503 13443 13510 13916
+ 112 13499
+ 13466 113
= 13918 13919
spec 13507 13441 13508
spec 13920 13502 13921
subst 13910 13911 13444 13917 13922
refl 13906
law 13924
subst 13909 13905 13444 13923 13925
+ 112 13492
+ 13463 113
= 13927 13928
spec 13507 13438 13508
spec 13929 13881 13930
subst 13904 13906 13445 13926 13931
refl 13900
law 13933
subst 13903 13899 13445 13932 13934
+ 112 13485
+ 13461 113
= 13936 13937
spec 13507 13436 13508
spec 13938 13882 13939
subst 13898 13900 13446 13935 13940
refl 13894
law 13942
subst 13897 13893 13446 13941 13943
+ 112 13478
+ 13459 113
= 13945 13946
spec 13507 64 13508
spec 13947 13883 13948
subst 13892 13894 13447 13944 13949
= 13433 113
= 13432 1
+ 1 5877
+ 51 13953
* 13954 13502
* 5 127
+ 5 13956
+ 51 13957
* 13958 13886
= 13959 1
+ 13436 13629
+ 64 13961
+ 13502 13962
+ 13461 13631
+ 13459 13964
+ 13886 13965
= 13966 1
+ 13441 13437
+ 13438 13968
+ 13436 13969
+ 64 13970
+ 5 13971
+ 13466 13462
+ 13463 13973
+ 13461 13974
+ 13459 13975
+ 17 13976
= 13977 1
+ 5 13970
+ 64 13979
+ 17 13975
+ 13459 13981
= 13982 13478
= 13981 1
+ 5 13969
+ 13436 13985
+ 17 13974
+ 13461 13987
= 13988 13485
= 13987 1
+ 5 13968
+ 13438 13991
+ 17 13973
+ 13463 13993
= 13994 13492
+ 17 13499
+ 13466 25
= 13996 13997
spec 13053 13441 13054
spec 13998 13437 13999
refl 13992
law 14001
subst 13995 13991 13881 14000 14002
+ 17 13492
+ 13463 25
= 14004 14005
spec 13053 13438 13054
spec 14006 13968 14007
subst 13990 13992 13882 14003 14008
refl 13986
law 14010
subst 13989 13985 13882 14009 14011
+ 17 13485
+ 13461 25
= 14013 14014
spec 13053 13436 13054
spec 14015 13969 14016
subst 13984 13986 13883 14012 14017
refl 13980
law 14019
subst 13983 13979 13883 14018 14020
+ 17 13478
+ 13459 25
= 14022 14023
spec 13053 64 13054
spec 14024 13970 14025
subst 13978 13980 13884 14021 14026
+ 13437 13962
+ 5 14028
+ 13462 13965
+ 17 14030
= 14031 25
= 14030 1
+ 13437 13961
+ 64 14034
+ 13462 13964
+ 13459 14036
= 14037 13478
= 14036 1
+ 13437 13629
+ 13436 14040
+ 13462 13631
+ 13461 14042
= 14043 13485
= 14042 1
+ 13437 13441
+ 13438 14046
+ 13462 13466
+ 13463 14048
= 14049 13492
spec 13518 13441 13519
refl 14047
law 14052
subst 14050 14046 13968 14051 14053
+ 13462 13492
+ 13463 13516
= 14055 14056
+ 12623 8
+ 12623 1
+ 5 14059
= 14058 14060
all 14061
spec 34 13437 2101
spec 14062 13438 14063
spec 14057 13441 14064
subst 14045 14047 13969 14054 14065
refl 14041
law 14067
subst 14044 14040 13969 14066 14068
+ 13462 13485
+ 13461 13516
= 14070 14071
spec 14062 13436 14063
spec 14072 13629 14073
subst 14039 14041 13970 14069 14074
refl 14035
law 14076
subst 14038 14034 13970 14075 14077
+ 13462 13478
+ 13459 13516
= 14079 14080
spec 14062 64 14063
spec 14081 13961 14082
subst 14033 14035 13971 14078 14083
refl 14029
law 14085
subst 14032 14028 13971 14084 14086
+ 13886 1
+ 17 13516
= 14088 14089
spec 12701 13437 12702
spec 14090 13962 14091
subst 13967 14029 13972 14087 14092
subst 13967 13972 13884 14027 14093
* 51 13502
* 13953 13502
+ 14095 14096
* 51 13886
* 13957 13886
+ 14098 14099
= 14100 1
+ 13502 14096
+ 13886 14099
= 14103 14088
= 14099 1
+ 13436 13441
+ 13837 14106
+ 13461 13466
+ 13839 14108
= 14109 1
+ 13438 14106
+ 64 14111
+ 13463 14108
+ 13459 14113
= 14114 13478
+ 13463 13485
+ 13461 13492
= 14116 14117
+ 13559 1
+ 5 14119
= 13562 14120
all 14121
spec 34 13438 2101
spec 14122 13436 14123
spec 14118 13441 14124
refl 14112
law 14126
subst 14115 14111 13961 14125 14127
spec 13842 14106 13843
subst 14110 14112 13962 14128 14129
* 5877 13502
+ 13847 14131
* 5 13886
* 13956 13886
+ 14133 14134
= 14135 1
+ 13837 14131
+ 13839 14134
= 14138 13840
= 14134 1
* 5877 5
* 5877 13437
+ 14141 14142
* 13956 17
* 13956 13462
+ 14144 14145
= 14146 1
+ 13436 14142
+ 13461 14145
= 14149 13485
= 14145 1
* 112 13437
* 1 14152
* 127 13462
* 5 14154
= 14155 59
= 14154 1
* 541 112
* 1019 127
= 14159 13299
refl 14158
law 14161
subst 14160 541 13437 13858 14162
= 1 14159
* 1019 1
* 127 485
= 14165 14166
all 13321
spec 86 112 2101
spec 14168 17 14169
spec 14167 112 14170
subst 14164 14158 14152 14171 14162
subst 14157 14158 13685 14163 14172
subst 14157 13685 13440 13699 14173
refl 14153
law 14175
subst 14156 14152 13440 14174 14176
* 13956 1
* 5 13307
= 14178 14179
spec 85 112 13304
spec 14180 13437 14181
subst 14151 14153 13441 14177 14182
refl 14148
law 14184
subst 14150 14142 13441 14183 14185
+ 1 14145
= 14146 14187
= 14144 1
* 1 148
* 5 146
= 14191 59
spec 13856 5 13857
refl 14190
law 14194
subst 14192 148 13435 14193 14195
spec 14180 5 14181
subst 14189 14190 13436 14196 14197
refl 14143
law 14199
subst 14188 14141 13436 14198 14200
subst 14147 14148 14106 14186 14201
* 13956 25
+ 14144 14178
= 14203 14204
* 17 244
* 14206 8
* 14206 5
* 14206 1
+ 14208 14209
= 14207 14210
all 14211
spec 74 5877 2101
spec 14212 5 14213
spec 14205 13437 14214
subst 14140 14143 14106 14202 14215
refl 14137
law 14217
subst 14139 14131 14106 14216 14218
+ 1 14134
= 14135 14220
refl 14132
law 14222
subst 14221 13847 13837 13852 14223
subst 14136 14137 14107 14219 14224
* 13957 1
+ 59 14178
= 14226 14227
spec 79 5877 12874
spec 14228 13502 14229
subst 14105 14132 14107 14225 14230
subst 14105 14107 13962 14130 14231
refl 14102
law 14233
subst 14104 14096 13962 14232 14234
+ 1 14099
= 14100 14236
= 14098 1
* 51 13437
+ 218 14239
* 51 13462
+ 6966 14241
= 14242 1
+ 5 14239
+ 17 14241
= 14245 25
spec 56 13437 2101
refl 14244
law 14248
subst 14246 14239 13437 14247 14249
+ 1 14241
= 14242 14251
spec 56 5 2101
refl 14240
law 14254
subst 14252 218 5 14253 14255
subst 14243 14244 13502 14250 14256
* 51 25
+ 6966 55
= 14258 14259
* 51 8
+ 218 55
= 14261 14262
all 14263
spec 74 51 2101
spec 14264 5 14265
spec 14260 13437 14266
subst 14238 14240 13502 14257 14267
refl 14097
law 14269
subst 14237 14095 13502 14268 14270
subst 14101 14102 13963 14235 14271
* 13958 1
+ 55 14226
= 14273 14274
spec 12966 13953 12967
spec 14275 13502 14276
subst 13960 14097 13963 14272 14277
subst 13960 13963 13884 14094 14278
* 13954 634
* 13958 13431
= 14281 14273
refl 14280
law 14283
subst 14282 634 13502 13862 14284
* 1 13431
= 13432 14286
= 838 1
+ 13953 51
+ 13957 51
= 14290 1
+ 51 5877
+ 1 14292
+ 5 353
+ 51 8
= 14294 14295
spec 34 1 2101
spec 33 51 14297
spec 14296 5877 14298
+ 5877 51
+ 1 14300
+ 13956 51
+ 5 14302
= 14303 8
+ 13956 1
+ 1 13956
= 14305 14306
spec 15 5877 2101
spec 14307 51 14308
refl 14301
law 14310
subst 14304 14300 14292 14309 14311
+ 13957 1
+ 5 14305
= 14313 14314
spec 22 5877 12744
spec 14315 51 14316
subst 14291 14301 14293 14312 14317
subst 14291 14293 13954 14299 14318
s 13953
= 1 14290
+ 13953 0
s 14322
+ 13957 0
s 14324
= 14325 193
add0 13953
law 14327
refl 14323
law 14329
subst 14326 14322 13953 14328 14330
addS 13953 0
law 14332
subst 14291 14323 14320 14331 14333
refl 14289
law 14335
subst 14321 14289 14320 14334 14336
= 838 193
= 740 1
* 13604 1
* 12943 5
= 14341 1
+ 55 485
+ 218 13660
= 14344 1
+ 1 485
+ 5 13660
= 14347 8
spec 13856 1 13857
refl 14346
law 14350
subst 14348 485 5877 14349 14351
+ 1 13660
= 14344 14353
refl 14343
law 14355
subst 14354 55 1 13366 14356
subst 14345 14346 13953 14352 14357
* 12943 1
+ 55 13307
= 14359 14360
spec 12966 112 12967
spec 14361 1 14362
subst 14342 14343 13953 14358 14363
= 740 64
refl 363
law 14366
subst 14365 237 13604 13830 14367
subst 14339 14340 13953 14364 14368
refl 633
law 14370
subst 14338 363 13953 14369 14371
subst 14288 14320 14289 14337 14372
subst 14288 14289 13954 14319 14373
refl 635
law 14375
subst 14287 633 13954 14374 14376
subst 13952 14280 13955 14285 14377
subst 13952 13955 13884 14279 14378
refl 636
law 14380
subst 13951 635 13884 14379 14381
subst 13434 13885 13447 13950 14382
subst 13434 13447 640 13880 14383
gen 14384
gen 14385
gen 14386
gen 14387
mp 645 13430 14388
intro 14389
imp 614 12177
all 14391
imp 14392 89
all 14393
imp 14394 89
imp 204 14395
all 14396
spec 14396 1 2101
spec 92 1 2101
mp 92 14398 14399
intro 14400
imp 362 12177
all 14402
imp 14403 89
all 14404
imp 14405 89
imp 571 14406
imp 14396 14407
all 14408
imp 236 623
all 14410
imp 14411 89
all 14412
imp 14413 89
imp 97 14414
ind 14396
* 6 112
s 14417
* 14418 1
* 378 0
s 14420
= 14419 14421
imp 14422 89
all 14423
imp 14424 89
imp 236 14425
all 14426
spec 14412 0 2101
mp 14427 14428 3349
intro 14429
intro 14430
mp 14415 14416 14431
spec 11388 5 11389
mp 102 14433 11391
mp 571 14434 2101
mp 204 2101 14435
* 437 17
s 14437
= 12187 14438
imp 14439 89
all 14440
imp 14441 89
imp 3887 14442
all 14443
imp 14444 89
all 14445
imp 14446 89
* 576 5
= 14448 12396
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
= 169 112
imp 14455 89
all 14456
imp 14457 89
= 113 112
imp 14459 89
all 14460
imp 14461 89
* 689 5
= 14463 12407
imp 14464 89
all 14465
imp 14466 89
imp 14467 89
all 14468
imp 14469 89
imp 1893 14470
imp 12335 14471
imp 10924 14472
imp 10917 14473
imp 10463 10966
imp 476 14475
all 14476
* 857 5
s 12432
= 14478 14479
imp 14480 89
all 14481
imp 14482 89
imp 14483 89
all 14484
imp 14485 89
imp 571 14486
imp 11047 14487
imp 14477 14488
imp 10962 14489
all 14490
= 353 426
imp 14492 89
all 14493
imp 14494 89
= 59 272
imp 14496 89
all 14497
imp 14498 89
imp 556 14499
imp 476 14500
all 14501
* 9724 5
* 7561 1
s 14504
= 14503 14505
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
all 14510
imp 14511 89
imp 571 14512
imp 567 14513
imp 14502 14514
imp 14495 14515
all 14516
all 14517
spec 592 112 2101
spec 14518 17 14519
spec 14491 17 14520
spec 14474 5 14521
mp 552 14522 2101
mp 563 14523 2101
spec 92 17 2101
mp 14462 14524 14525
mp 14458 14526 2101
* 994 17
s 14528
= 12539 14529
imp 14530 89
all 14531
imp 14532 89
imp 1246 14533
all 14534
imp 14535 89
all 14536
imp 14537 89
* 11213 1
* 1365 17
s 14540
= 14539 14541
imp 14542 89
all 14543
imp 14544 89
imp 1041 14545
all 14546
imp 14547 89
all 14548
imp 14549 89
* 127 14529
+ 14551 17
* 994 14552
s 14553
= 12539 14554
imp 14555 89
all 14556
imp 14557 89
imp 1246 14558
all 14559
* 17 12396
+ 14561 1
spec 14548 14562 2101
* 9724 1
= 14564 5
imp 14565 89
all 14566
imp 14567 89
s 12615
* 12235 14569
* 112 14569
+ 14571 5
* 437 14572
s 14573
= 1 14554
* 994 1
s 14576
* 127 14577
+ 14578 1
* 994 14579
s 14580
* 12513 14577
= 14581 14582
* 1365 1
s 14584
* 5 14585
+ 14586 1
* 1365 14587
s 14588
* 1365 5
s 14590
* 14591 14585
= 14589 14592
all 14593
spec 602 437 2101
spec 14594 112 14595
spec 14583 5 14596
refl 14574
law 14598
subst 14575 14574 14570 14597 14599
* 12513 14529
= 12539 14601
imp 14602 89
all 14603
imp 14604 89
* 1365 244
s 14606
= 14564 14607
imp 14608 89
all 14609
imp 14610 89
* 14607 5
= 14564 14612
imp 14613 89
all 14614
imp 14615 89
imp 14611 14616
= 12465 17
imp 14618 89
all 14619
imp 14620 89
= 12465 69
imp 14622 89
all 14623
imp 14624 89
imp 14621 14625
all 14626
* 193 419
s 14628
spec 496 14629 2101
spec 14627 12235 14630
spec 14617 14569 14631
= 14539 14607
imp 14633 89
all 14634
imp 14635 89
imp 906 14636
spec 14637 1 2101
mp 1067 14638 4067
mp 12543 14632 14639
mp 14605 2101 14640
intro 14641
* 1365 112
s 14643
* 14607 14644
= 14539 14645
imp 14646 89
all 14647
imp 14648 89
subst 3352 1 127 2101 3450
* 1349 1
= 14651 5
imp 14652 89
all 14653
imp 14654 89
* 14569 12235
= 1 14601
* 12513 1
* 1 12513
= 14658 14659
spec 66 12235 2101
spec 14660 14569 14661
refl 14570
law 14663
subst 14657 14570 14656 14662 14664
* 978 1
= 14666 14529
imp 14667 89
all 14668
imp 14669 89
= 14651 14644
imp 14671 89
all 14672
imp 14673 89
* 14644 5
= 14651 14675
imp 14676 89
all 14677
imp 14678 89
imp 14674 14679
* 4860 1
= 14681 17
imp 14682 89
all 14683
imp 14684 89
= 14681 69
imp 14686 89
all 14687
imp 14688 89
imp 14685 14689
all 14690
spec 496 421 2101
spec 14691 14569 14692
spec 14680 12235 14693
* 421 17
= 14695 14569
spec 14668 17 2101
mp 14696 14697 2101
intro 14698
mp 14670 14694 14699
subst 14655 14656 14570 14665 14700
subst 14649 127 1 14650 14701
mp 14605 2101 14702
intro 14703
mp 4009 14642 14704
intro 14705
dne 14706
subst 14568 14570 14574 14600 14707
intro 14708
gen 14709
mp 14560 14563 14710
intro 14711
mp 14550 2101 14712
intro 14713
gen 14714
mp 14451 2101 14715
intro 14716
dne 14717
mp 14538 2101 14718
intro 14719
gen 14720
mp 14454 14527 14721
intro 14722
dne 14723
mp 14447 2101 14724
intro 14725
gen 14726
mp 14394 14436 14727
intro 14728
dne 14729
intro 14730
intro 14731
gen 14732
mp 14409 14432 14733
mp 14397 14401 14734
intro 14735
intro 14736
gen 14737
gen 14738
mp 632 14390 14739
intro 14740
* 17 9657
+ 14742 5
* 112 14743
s 14744
= 14745 1
* 17 17
* 5 14747
* 1 14748
* 1 17
+ 14750 13459
+ 14749 14751
+ 51 14752
s 541
* 14754 9657
= 1 14755
= 14755 1
+ 51 13459
+ 51 14750
* 14758 14759
+ 51 13437
+ 51 13435
* 14761 14762
= 14763 1
+ 14749 13459
+ 14759 14765
* 5 13440
+ 14767 13437
+ 14762 14768
= 14769 1
+ 14750 14765
+ 51 14771
+ 13435 14768
+ 51 14773
= 14774 353
+ 14767 1
+ 13435 14776
+ 13435 1
+ 14767 14778
= 14777 14779
+ 13460 8
+ 13460 1
+ 5 14782
= 14781 14783
all 14784
spec 34 14750 2101
spec 14785 14749 14786
spec 14780 13459 14787
refl 14772
law 14789
subst 14775 14771 14752 14788 14790
+ 14762 1
+ 51 14778
= 14792 14793
+ 12962 1
= 14795 14295
all 14796
spec 23 51 2101
spec 14797 14750 14798
spec 14794 14765 14799
subst 14770 14772 14753 14791 14800
* 51 14759
* 13459 14759
+ 14802 14803
* 51 14762
* 13437 14762
+ 14805 14806
= 14807 1
+ 14759 14803
+ 14762 14806
= 14810 14792
= 14806 1
+ 13459 14749
+ 13437 1
+ 1 13437
= 14814 14815
spec 15 13459 2101
spec 14816 14749 14817
* 13459 14750
+ 13757 14819
* 13437 51
* 13437 13435
+ 14821 14822
= 14823 1
+ 13459 14819
+ 13437 14822
= 14826 14814
= 14822 1
* 1 14747
* 5 14829
* 5 13439
* 17 14831
= 14832 1
* 64 14747
spec 13766 14747 13767
* 59 14747
* 69 13439
* 1 13439
= 14837 14838
= 70 14750
spec 66 5 2101
spec 14840 1 14841
refl 14836
law 14843
subst 14839 59 64 14842 14844
= 1 14837
* 148 1
* 112 59
= 14847 14848
all 14849
spec 86 5 2101
spec 14850 1 14851
spec 84 14747 14852
subst 14846 14836 14830 14853 14844
subst 14833 14836 14834 14845 14854
subst 14833 14834 14749 14835 14855
* 17 14750
* 5 14857
* 112 13435
* 17 14859
= 14860 70
= 14859 1
* 14750 17
* 13435 1
* 5 485
= 14864 14865
spec 85 17 13304
spec 14866 17 14867
* 70 17
* 148 112
= 14870 5877
= 485 5877
spec 66 17 2101
spec 14872 1 14873
refl 14869
law 14875
subst 14871 70 14750 14874 14876
= 1 14870
spec 13696 1 13697
spec 14849 17 14879
subst 14878 14869 14857 14880 14876
subst 14862 14869 14863 14877 14881
subst 14862 14863 14829 14868 14882
refl 14858
law 14884
subst 14861 14857 14829 14883 14885
* 17 485
= 13784 14887
spec 14850 17 14851
spec 14888 14750 14889
subst 14828 14858 14830 14886 14890
subst 14828 14830 14749 14856 14891
refl 14825
law 14893
subst 14827 14819 14749 14892 14894
+ 1 14822
= 14823 14896
spec 53 13459 2101
refl 14820
law 14899
subst 14897 13757 13459 14898 14900
subst 14824 14825 14813 14895 14901
* 13437 353
+ 14821 13784
= 14903 14904
* 13462 8
* 13462 5
+ 14907 13690
= 14906 14908
all 14909
spec 74 13459 2101
spec 14910 51 14911
spec 14905 14750 14912
subst 14812 14820 14813 14902 14913
subst 14812 14813 14765 14818 14914
refl 14809
law 14916
subst 14811 14803 14765 14915 14917
+ 1 14806
= 14807 14919
= 14805 1
* 51 51
* 51 14750
+ 14922 14923
* 51 13435
+ 14922 14925
= 14926 1
+ 51 14923
+ 51 14925
= 14929 353
spec 56 14750 2101
refl 14928
law 14932
subst 14930 14923 14750 14931 14933
+ 1 14925
= 14926 14935
spec 56 51 2101
refl 14924
law 14938
subst 14936 14922 51 14937 14939
subst 14927 14928 14759 14934 14940
* 51 353
+ 14922 55
= 14942 14943
spec 14264 51 14265
spec 14944 14750 14945
subst 14921 14924 14759 14941 14946
refl 14804
law 14948
subst 14920 14802 14759 14947 14949
subst 14808 14809 14766 14918 14950
* 14761 1
+ 55 13784
= 14952 14953
spec 12966 13459 12967
spec 14954 14759 14955
subst 14764 14804 14766 14951 14956
subst 14764 14766 14753 14801 14957
* 14758 594
* 14761 9657
= 14960 14952
= 9657 1
+ 14750 51
+ 1 13435
= 14778 14964
spec 15 14750 2101
spec 14965 51 14966
s 14750
+ 13435 51
= 1 14969
= 14969 1
+ 14750 0
s 14972
+ 13435 0
s 14974
= 14975 193
add0 14750
law 14977
refl 14973
law 14979
subst 14976 14972 14750 14978 14980
addS 14750 0
law 14982
subst 14971 14973 14968 14981 14983
refl 14963
law 14985
subst 14970 14963 14968 14984 14986
= 9657 193
refl 594
law 14989
subst 14988 70 14750 14874 14990
subst 14962 14968 14963 14987 14991
subst 14962 14963 14759 14967 14992
refl 14959
law 14994
subst 14961 594 14759 14993 14995
* 1 9657
= 14755 14997
= 14754 1
+ 13459 51
spec 14816 51 14817
s 13459
+ 13437 51
= 1 15003
= 15003 1
+ 13459 0
s 15006
+ 13437 0
s 15008
= 15009 193
add0 13459
law 15011
refl 15007
law 15013
subst 15010 15006 13459 15012 15014
addS 13459 0
law 15016
subst 15005 15007 15002 15015 15017
refl 15000
law 15019
subst 15004 15000 15002 15018 15020
= 14754 193
spec 14872 5 14873
refl 306
law 15024
subst 15022 69 13459 15023 15025
subst 14999 15002 15000 15021 15026
subst 14999 15000 14758 15001 15027
refl 599
law 15029
subst 14998 306 14758 15028 15030
subst 14757 14959 14760 14996 15031
subst 14757 14760 14753 14958 15032
subst 14756 599 14753 15033 15030
+ 14752 51
+ 13435 13437
+ 14767 15036
+ 15037 51
= 15038 1
+ 51 14751
+ 14749 15040
+ 14767 353
+ 51 14776
= 15042 15043
* 17 13465
+ 15045 8
+ 15045 1
+ 5 15047
= 15046 15048
all 15049
spec 34 14749 2101
spec 15050 51 15051
spec 15044 14751 15052
+ 14751 51
+ 14749 15054
+ 15036 51
+ 14767 15056
= 15057 14776
= 15056 1
+ 14750 14758
+ 13435 353
= 15061 14793
spec 14785 51 14786
spec 15062 13459 15063
+ 14750 15000
+ 13435 15003
= 15066 14778
refl 15065
law 15068
subst 15067 15000 14758 15001 15069
+ 15036 1
+ 13435 14814
= 15071 15072
+ 13460 5
+ 15074 1
= 15075 14781
all 15076
spec 23 14750 2101
spec 15077 13459 15078
spec 15073 51 15079
subst 15059 15065 15060 15070 15080
subst 15059 15060 15040 15064 15081
refl 15055
law 15083
subst 15058 15054 15040 15082 15084
+ 15037 1
+ 14767 15071
= 15086 15087
+ 15045 5
+ 15089 1
= 15090 15046
all 15091
spec 23 14749 2101
spec 15092 14751 15093
spec 15088 51 15094
subst 15039 15055 15041 15085 15095
subst 15039 15041 14753 15053 15096
s 14752
= 1 15038
+ 14752 0
s 15100
+ 15037 0
s 15102
= 15103 193
add0 14752
law 15105
refl 15101
law 15107
subst 15104 15100 14752 15106 15108
addS 14752 0
law 15110
subst 15039 15101 15098 15109 15111
refl 15035
law 15113
subst 15099 15035 15098 15112 15114
= 14745 193
= 14744 1
* 1 13459
+ 15118 5
+ 1 15119
* 17 15120
* 5 13437
+ 15122 17
+ 5 15123
* 112 15124
= 15125 1
* 17 15119
+ 70 15127
* 112 15123
+ 148 15129
= 15130 1
+ 14750 15127
+ 13435 15129
= 15133 14778
= 15129 1
* 17 15118
+ 15136 69
* 112 15122
+ 15138 541
= 15139 1
+ 14749 69
+ 14767 541
= 15142 14776
refl 15141
law 15144
subst 15143 69 13459 15023 15145
+ 1 541
= 15139 15147
= 15138 1
* 17 13459
* 1 15150
* 5 14152
= 15152 59
= 14152 1
* 13459 17
spec 14888 17 14889
* 69 17
= 14158 5877
refl 15157
law 15159
subst 15158 69 13459 15023 15160
= 1 14158
* 541 1
* 112 70
= 15163 15164
spec 13696 5 13697
spec 15165 17 15166
subst 15162 15157 15150 15167 15160
subst 15154 15157 15155 15161 15168
subst 15154 15155 14748 15156 15169
refl 15151
law 15171
subst 15153 15150 14748 15170 15172
* 14750 13459
spec 14866 13459 14867
* 70 13459
* 148 13437
= 15177 13438
refl 15176
law 15179
subst 15178 70 14750 14874 15180
= 1 15177
spec 14849 13459 14879
subst 15182 15176 15136 15183 15180
subst 15149 15176 15174 15181 15184
subst 15149 15174 15151 15175 15185
subst 15149 15151 14749 15173 15186
refl 15137
law 15188
subst 15148 15136 14749 15187 15189
subst 15140 15141 14765 15146 15190
+ 15122 1
* 112 15192
+ 15138 485
= 15193 15194
spec 13663 15118 13664
spec 15195 5 15196
subst 15135 15137 14765 15191 15197
refl 15132
law 15199
subst 15134 15127 14765 15198 15200
+ 1 15129
= 15130 15202
refl 15128
law 15204
subst 15203 70 14750 14874 15205
subst 15131 15132 14771 15201 15206
spec 13663 1 13664
spec 12810 15119 15208
subst 15126 15128 14771 15207 15209
subst 15126 14771 14752 14788 15210
= 14744 485
= 14743 1
+ 15119 1
+ 15123 5
= 15215 1
+ 15118 13
+ 15122 8
+ 5 15192
= 15218 15219
* 17 13462
+ 15221 8
+ 15221 1
+ 5 15223
= 15222 15224
all 15225
spec 34 15118 2101
spec 15226 1 15227
spec 15220 5 15228
+ 15118 8
+ 15122 18
= 15231 15192
refl 15230
law 15233
subst 15232 8 13 13011 15234
+ 15123 1
+ 15122 25
= 15236 15237
+ 15221 5
+ 15239 1
= 15240 15222
all 15241
spec 23 15118 2101
spec 15242 5 15243
spec 15238 1 15244
subst 15216 15230 15217 15235 15245
subst 15216 15217 15120 15229 15246
= 14743 13
= 14742 1
* 5 14759
* 17 14762
= 15251 1
+ 5 15118
spec 12150 15118 12151
* 5 14750
+ 12794 15255
* 17 13435
+ 12797 15257
= 15258 1
+ 5 15255
+ 17 15257
= 15261 25
= 15257 1
* 64 17
spec 13766 17 13767
* 59 17
* 69 112
= 15267 5877
refl 15266
law 15269
subst 15268 59 64 14842 15270
= 1 15267
spec 84 17 14852
subst 15272 15266 15255 15273 15270
subst 15263 15266 15264 15271 15274
subst 15263 15264 15118 15265 15275
refl 15260
law 15277
subst 15262 15255 15118 15276 15278
+ 1 15257
= 15258 15280
refl 15256
law 15282
subst 15281 12794 5 12820 15283
subst 15259 15260 15253 15279 15284
spec 12827 14750 12828
subst 15252 15256 15253 15285 15286
subst 15252 15253 15119 15254 15287
= 14742 70
refl 595
law 15290
subst 15289 594 14759 14993 15291
subst 15249 15250 15119 15288 15292
refl 596
law 15294
subst 15248 595 15119 15293 15295
subst 15213 15214 15120 15247 15296
refl 597
law 15298
subst 15212 596 15120 15297 15299
subst 15117 15121 14752 15211 15300
refl 598
law 15302
subst 15116 597 14752 15301 15303
subst 14746 15098 15035 15115 15304
subst 14746 15035 14753 15097 15305
subst 14746 14753 599 15034 15306
gen 15307
gen 15308
gen 15309
mp 603 14741 15310
intro 15311
* 6637 5
* 421 1
s 15314
= 15313 15315
imp 15316 89
all 15317
imp 15318 89
imp 15319 89
all 15320
imp 15321 89
= 58 244
imp 15323 89
all 15324
spec 10923 193 2101
spec 357 1 2101
mp 357 15326 15327
imp 807 186
imp 10771 15329
spec 3338 17 3339
spec 15330 112 15331
+ 193 5
= 15333 17
spec 612 5 2101
+ 6 17
= 15336 1
+ 51 13
+ 168 5
= 1 15339
= 15339 1
+ 51 17
+ 15342 5
= 15343 1
+ 51 18
= 15345 353
refl 14295
law 15347
subst 15346 8 13 13011 15348
+ 15342 1
+ 51 25
= 15350 15351
spec 14797 5 14798
spec 15352 1 15353
subst 15344 14295 15338 15349 15354
= 15339 13
= 168 1
+ 5 51
spec 12150 51 12151
+ 17 51
= 1 15360
= 15360 1
s 1475
+ 17 0
s 15364
= 15365 193
add0 5
law 15367
refl 15363
law 15369
subst 15366 1475 5 15368 15370
addS 5 0
law 15372
subst 15362 15363 6 15371 15373
refl 15358
law 15375
subst 15361 15358 6 15374 15376
subst 15357 15358 12962 15359 15377
refl 7
law 15379
subst 15356 6 12962 15378 15380
subst 15341 14795 15338 15355 15381
subst 15340 7 15338 15382 15380
+ 353 5
spec 14797 1 14798
spec 14796 5 15385
= 15336 42
= 6 1
+ 1 51
spec 15 1 2101
spec 14 51 15390
= 1 15358
= 15358 1
s 1478
= 15363 193
add0 1
law 15396
refl 15394
law 15398
subst 15395 1478 1 15397 15399
addS 1 0
law 15401
subst 15393 15394 193 15400 15402
refl 15389
law 15404
subst 15392 15389 193 15403 15405
subst 15388 15389 353 15391 15406
refl 15333
law 15408
subst 15387 193 353 15407 15409
subst 15337 15384 15338 15386 15410
subst 15337 15338 7 15383 15411
subst 15337 7 17 2101 15412
mp 15334 15335 15413
intro 15414
mp 614 15332 15415
mp 8345 15416 2101
mp 1893 15328 15417
* 9691 5
s 14666
= 15419 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
* 6637 1
* 6636 6636
* 6636 15429
s 15430
= 15428 15431
imp 15432 89
all 15433
= 353 6636
imp 15435 89
all 15436
imp 15437 89
spec 539 572 2101
= 353 740
imp 15440 89
all 15441
imp 15442 89
imp 476 15443
imp 12343 15444
spec 483 168 2101
spec 15445 244 15446
mp 12339 15447 12374
mp 10962 15448 2101
mp 15438 15439 15449
* 2107 5
s 14651
= 15451 15452
imp 15453 89
all 15454
imp 15455 89
imp 15456 89
all 15457
imp 15458 89
* 418 17
* 418 9690
* 15460 15461
+ 15462 5
* 9691 15463
= 15464 15420
imp 15465 89
all 15466
imp 15467 89
* 237 6636
* 1875 15469
+ 15470 1
spec 15457 15471 2101
* 6637 15471
* 421 15470
s 15474
= 15473 15475
spec 15466 15470 2101
= 15464 1
* 6637 15470
+ 15479 15428
* 9691 15462
+ 15481 15419
= 15482 1
+ 15479 15431
* 9690 9690
* 9690 15485
s 15486
+ 15481 15487
= 15488 1
* 688 15470
s 15490
+ 15479 15491
* 1460 15462
s 15493
+ 15481 15494
= 15495 1
+ 6637 688
* 15497 15470
s 15498
+ 9691 1460
* 15500 15462
s 15501
* 1 15462
s 15503
= 15502 15504
= 1 978
= 978 1
+ 237 168
* 15508 419
s 15509
+ 418 237
* 15511 426
s 15512
= 15513 1
+ 6636 688
s 15515
= 1 15500
+ 9691 1
+ 9690 1
s 15519
= 15518 15520
spec 11 6636 2101
spec 15521 688 15522
refl 15497
law 15524
subst 15517 15497 15516 15523 15525
= 15513 193
* 15511 1
+ 743 363
= 15528 15529
+ 254 5
* 15531 1
+ 11592 59
= 15532 15533
all 15534
spec 80 237 2101
spec 15535 168 15536
spec 15530 419 15537
refl 15510
law 15539
subst 15527 15509 15515 15538 15540
subst 15514 15516 15497 15526 15541
* 1 426
s 15543
= 978 15544
+ 237 17
s 15546
= 1 15511
addS 237 17
law 15549
refl 15508
law 15551
subst 15548 15508 15547 15550 15552
= 254 193
+ 418 112
= 1 15555
refl 15546
law 15557
subst 15556 15546 127 2101 15558
refl 418
law 15560
subst 15554 127 15546 15559 15561
subst 12974 15547 15508 15553 15562
refl 421
law 15564
subst 15545 418 15508 15563 15565
subst 15507 15510 15497 15542 15566
subst 15506 421 15497 15567 15565
refl 15499
law 15569
subst 15505 15497 421 15568 15570
+ 15479 15490
s 15572
+ 15481 15493
s 15574
= 15575 193
= 1 15501
* 15500 1
* 9691 1
* 1460 1
+ 15579 15580
= 15578 15581
+ 2107 5
* 15583 1
* 2107 1
+ 15585 59
= 15584 15586
all 15587
spec 80 6637 2101
spec 15588 688 15589
spec 15582 15470 15590
refl 15498
law 15592
subst 15577 15498 15572 15591 15593
refl 15573
law 15595
subst 15576 15572 15498 15594 15596
addS 15479 15490
law 15598
subst 15496 15573 15499 15597 15599
subst 15496 15499 15475 15571 15600
+ 15481 193
= 15488 15602
= 1 15493
= 15493 1
* 168 1875
* 419 15469
* 15606 15607
* 426 15461
* 1 15609
= 15610 15486
* 237 15460
= 1 15612
= 15612 1
* 168 5
* 237 15615
* 237 17
* 418 15617
= 15618 743
refl 15616
law 15620
subst 15619 15615 419 2101 15621
+ 15122 13435
+ 13459 15623
+ 5 15624
= 1 15618
= 15618 1
+ 5 13459
* 13604 15628
* 12943 13442
= 15630 1
+ 15628 15623
+ 13442 1
+ 17 14814
= 15633 15634
spec 12701 13459 12702
spec 15635 15623 15636
* 51 15628
* 112 15628
+ 15638 15639
* 51 13442
* 127 13442
+ 15641 15642
= 15643 1
+ 15628 15639
+ 13442 15642
= 15646 15633
= 15642 1
+ 13435 15122
+ 1 13460
= 14782 15650
spec 15 13435 2101
spec 15651 15122 15652
* 112 13459
+ 148 15654
* 127 13437
+ 146 15656
= 15657 1
+ 13435 15654
+ 13460 15656
= 15660 14782
= 15656 1
* 5 541
* 17 1019
= 15664 70
refl 15663
law 15666
subst 15665 541 13437 13858 15667
* 13435 17
* 13460 1
* 17 13307
= 15670 15671
spec 14850 112 14851
spec 15672 17 15673
* 148 17
* 146 112
= 15676 5877
refl 15675
law 15678
subst 15677 148 13435 14193 15679
= 1 15676
* 146 1
* 127 70
= 15682 15683
spec 14168 5 14169
spec 15684 17 15685
subst 15681 15675 15654 15686 15679
subst 15662 15675 15669 15680 15687
subst 15662 15669 15663 15674 15688
subst 15662 15663 15122 15668 15689
refl 15659
law 15691
subst 15661 15654 15122 15690 15692
+ 1 15656
= 15657 15694
refl 15655
law 15696
subst 15695 148 13435 14193 15697
subst 15658 15659 15649 15693 15698
* 127 25
+ 146 13307
= 15700 15701
* 244 8
+ 13309 12959
= 15703 15704
all 15705
spec 74 112 2101
spec 15706 5 15707
spec 15702 13459 15708
subst 15648 15655 15649 15699 15709
subst 15648 15649 15623 15653 15710
refl 15645
law 15712
subst 15647 15639 15623 15711 15713
+ 1 15642
= 15643 15715
= 15641 1
* 51 13459
+ 218 15718
+ 6966 14239
= 15720 1
+ 5 15718
+ 17 14239
= 15723 25
spec 56 13459 2101
refl 15722
law 15726
subst 15724 15718 13459 15725 15727
+ 1 14239
= 15720 15729
refl 15719
law 15731
subst 15730 218 5 14253 15732
subst 15721 15722 15628 15728 15733
spec 14260 13459 14266
subst 15717 15719 15628 15734 15735
refl 15640
law 15737
subst 15716 15638 15628 15736 15738
subst 15644 15645 15632 15714 15739
spec 14361 15628 14362
subst 15631 15640 15632 15740 15741
subst 15631 15632 15625 15637 15742
* 13604 15615
* 12943 15617
= 15745 14359
= 15617 1
* 15342 5
* 13604 17
= 15749 1
+ 218 69
+ 6966 541
= 15752 1
+ 5 69
+ 17 541
= 15755 25
refl 15754
law 15757
subst 15756 69 13459 15023 15758
= 15752 15147
refl 15751
law 15761
subst 15760 218 5 14253 15762
subst 15753 15754 15628 15759 15763
= 14340 14343
spec 12966 17 12967
spec 15765 5 15766
subst 15750 15751 15628 15764 15767
= 15617 14750
= 237 1
spec 10578 51 10579
= 1 13812
= 13812 1
= 13817 193
add0 17
law 15775
refl 15365
law 15777
subst 15774 15364 17 15776 15778
addS 17 0
law 15780
subst 15773 15365 168 15779 15781
refl 15360
law 15783
subst 15772 15360 168 15782 15784
subst 15770 15360 15342 15771 15785
refl 15615
law 15787
subst 15769 168 15342 15786 15788
subst 15747 15748 15628 15768 15789
refl 15744
law 15791
subst 15746 15615 15628 15790 15792
* 1 15617
= 15618 15794
subst 15795 237 13604 13830 15621
subst 15627 15744 15629 15793 15796
subst 15627 15629 15625 15743 15797
subst 15626 15616 15625 15798 15621
+ 5 13435
* 15342 15800
+ 17 13460
* 13604 15802
= 15803 1
+ 13459 15122
+ 15800 15805
+ 13437 15221
+ 15802 15807
= 15808 1
+ 13435 15805
+ 5 15810
+ 13460 15807
+ 17 15812
= 15813 25
= 15812 1
+ 13459 15649
+ 13460 15221
+ 13437 15817
= 15818 14814
refl 15816
law 15820
subst 15819 15649 15623 15653 15821
+ 13460 14814
+ 13437 14782
= 15823 15824
+ 13575 8
+ 13575 1
+ 5 15827
= 15826 15828
all 15829
spec 34 13435 2101
spec 15830 13459 15831
spec 15825 15122 15832
subst 15815 15816 15624 15822 15833
refl 15811
law 15835
subst 15814 15810 15624 15834 15836
+ 15802 1
+ 17 14782
= 15838 15839
spec 12701 13435 12702
spec 15840 15805 15841
subst 15809 15811 15625 15837 15842
* 51 15800
* 17 15800
+ 15844 15845
* 51 15802
* 112 15802
+ 15847 15848
= 15849 1
+ 15800 15845
+ 15802 15848
= 15852 15838
= 15848 1
+ 69 15257
* 112 13460
+ 541 15856
= 15857 1
+ 13459 15257
+ 13437 15856
= 15860 14814
= 15856 1
* 13459 112
spec 14888 112 14889
* 541 127
= 15865 13299
refl 15267
law 15867
subst 15866 69 13459 15023 15868
= 1 15865
spec 15165 112 15166
subst 15870 15267 15257 15871 15868
subst 15862 15267 15863 15869 15872
subst 15862 15863 15122 15864 15873
refl 15859
law 15875
subst 15861 15257 15122 15874 15876
+ 1 15856
= 15857 15878
refl 15855
law 15880
subst 15879 69 13459 15023 15881
subst 15858 15859 15805 15877 15882
* 112 25
+ 541 485
= 15884 15885
spec 13663 5 13664
spec 15886 13435 15887
subst 15854 15855 15805 15883 15888
refl 15851
law 15890
subst 15853 15845 15805 15889 15891
+ 1 15848
= 15849 15893
= 15847 1
+ 218 14925
* 51 13460
+ 6966 15897
= 15898 1
+ 5 14925
+ 17 15897
= 15901 25
spec 56 13435 2101
refl 15900
law 15904
subst 15902 14925 13435 15903 15905
+ 1 15897
= 15898 15907
refl 15896
law 15909
subst 15908 218 5 14253 15910
subst 15899 15900 15800 15906 15911
spec 14260 13435 14266
subst 15895 15896 15800 15912 15913
refl 15846
law 15915
subst 15894 15844 15800 15914 15916
subst 15850 15851 15806 15892 15917
spec 15765 15800 15766
subst 15804 15846 15806 15918 15919
subst 15804 15806 15625 15843 15920
* 15342 1875
* 13604 15460
= 15923 14340
= 15460 1
* 13604 5
* 12943 17
= 15927 1
+ 218 148
+ 6966 146
= 15930 1
+ 5 148
+ 17 146
= 15933 25
refl 15932
law 15935
subst 15934 148 13435 14193 15936
+ 1 146
= 15930 15938
refl 15929
law 15940
subst 15939 218 5 14253 15941
subst 15931 15932 15800 15937 15942
spec 14361 5 14362
subst 15928 15929 15800 15943 15944
= 15460 14750
refl 1875
law 15947
subst 15946 237 13604 13830 15948
subst 15925 15926 15800 15945 15949
refl 15922
law 15951
subst 15924 1875 15800 15950 15952
* 1 15460
= 15612 15954
refl 15606
law 15956
subst 15955 168 15342 15786 15957
subst 15614 15922 15801 15953 15958
subst 15614 15801 15625 15921 15959
subst 15614 15625 15616 15799 15960
subst 15614 15616 6636 15622 15961
subst 15613 15606 6636 15962 15957
* 9690 1
= 15964 15486
= 1 15609
= 15609 1
* 419 237
* 15968 6636
* 426 418
* 15970 9690
* 1 9690
= 15971 15972
* 426 1
= 15974 15543
spec 66 419 2101
spec 15975 237 15976
refl 15969
law 15978
subst 15973 15968 6636 15977 15979
= 1 15971
* 15970 1
* 426 743
= 15982 15983
* 9929 1
* 272 59
= 15985 15986
all 15987
spec 86 419 2101
spec 15988 237 15989
spec 15984 6636 15990
subst 15981 15969 15607 15991 15979
subst 15967 15969 15429 15980 15992
refl 15607
law 15994
subst 15966 15607 15429 15993 15995
refl 15430
law 15997
subst 15965 15429 15607 15996 15998
subst 15611 6636 15606 15963 15999
* 15460 1
* 1460 16001
* 15612 15974
= 16002 16003
* 2121 59
* 272 1
* 740 16006
= 16005 16007
all 16008
* 11589 59
* 888 70
= 16010 16011
all 16012
all 16013
spec 547 168 2101
spec 16014 419 16015
spec 16009 1875 16016
spec 16004 15469 16017
subst 15605 15608 15430 16000 16018
refl 15490
law 16020
subst 15604 15490 15430 16019 16021
refl 15484
law 16023
subst 15603 15430 15490 16022 16024
subst 15489 15492 15475 15601 16025
+ 15481 1
= 15482 16027
refl 15480
law 16029
subst 16028 15428 15431 2101 16030
subst 15483 15484 15475 16026 16031
+ 15462 1
* 9691 16033
+ 15481 15579
= 16034 16035
* 2107 8
+ 15451 15585
= 16037 16038
all 16039
spec 74 6637 2101
spec 16040 15470 16041
spec 16036 1 16042
subst 15478 15480 15475 16032 16043
mp 15476 15477 16044
intro 16045
mp 15468 15472 16046
intro 16047
mp 15459 2101 16048
intro 16049
gen 16050
mp 15434 15450 16051
intro 16052
dne 16053
mp 15427 2101 16054
intro 16055
gen 16056
mp 15325 15418 16057
intro 16058
dne 16059
mp 15322 2101 16060
intro 16061
gen 16062
mp 570 2101 16063
intro 16064
dne 16065
intro 16066
intro 16067
intro 16068
intro 16069
gen 16070
gen 16071
gen 16072
gen 16073
mp 593 15312 16074
intro 16075
* 1019 69
= 16077 1
* 112 83
* 112 69
* 127 16080
= 16081 1
* 112 13765
* 146 148
= 1 16084
spec 15684 70 15685
refl 543
law 16087
subst 16085 543 16083 16086 16088
= 16081 13307
= 16080 1
* 17 148
= 1 16092
= 16092 1
= 16092 70
refl 13765
law 16096
subst 16095 70 14750 14874 16097
subst 16094 15255 15118 15276 16098
subst 16093 13765 15118 16099 16097
* 17 64
= 15654 1
* 1 69
= 15663 59
refl 16103
law 16105
subst 16104 69 13459 15023 16106
* 14750 5
spec 14866 5 14867
* 70 5
= 15675 14750
refl 16110
law 16112
subst 16111 70 14750 14874 16113
= 1 15675
spec 14849 5 14879
subst 16115 16110 16101 16116 16113
subst 16102 16110 16108 16114 16117
subst 16102 16108 16103 16109 16118
subst 16102 16103 15118 16107 16119
= 16080 485
refl 83
law 16122
subst 16121 59 64 14842 16123
subst 16091 16101 15118 16120 16124
subst 16091 15118 13765 16100 16125
refl 16079
law 16127
subst 16090 83 13765 16126 16128
subst 16082 16083 543 16089 16129
spec 14167 59 14170
subst 16078 16079 543 16130 16131
gen 16132
gen 16133
gen 16134
gen 16135
mp 548 16076 16136
intro 16137
spec 530 1 2101
mp 476 16139 2101
* 168 1
* 17 14747
s 16142
= 16141 16143
imp 16144 89
all 16145
imp 16146 89
s 59
* 6 16148
= 16149 534
spec 16145 16148 2101
s 64
* 193 16152
* 1 1
* 1 16154
s 16155
= 16153 16156
subst 8436 5 193 2101 8438
s 6
* 6 5
s 16160
* 16159 16161
= 16162 1
+ 16154 16155
+ 16154 16164
+ 16154 16165
+ 1 16166
+ 1 16167
+ 1 16168
+ 51 16169
+ 51 16170
* 193 193
* 193 16172
s 16173
* 6 6
* 6 16175
s 16176
= 1 16177
= 16177 1
+ 16170 51
+ 532 533
+ 532 16181
+ 532 16182
+ 5 16183
+ 5 16184
+ 5 16185
+ 51 16186
+ 16187 51
= 16188 1
+ 16169 51
+ 51 16190
+ 16186 51
+ 51 16192
= 16193 353
= 16192 1
+ 51 16168
+ 1 16196
spec 14296 16168 14298
+ 16168 51
+ 1 16199
+ 16185 51
+ 5 16201
= 16202 8
= 16201 1
+ 51 16167
+ 1 16205
spec 14296 16167 14298
+ 16167 51
+ 1 16208
+ 16184 51
+ 5 16210
= 16211 8
= 16210 1
+ 51 16166
+ 1 16214
spec 14296 16166 14298
+ 16166 51
+ 1 16217
+ 16183 51
+ 5 16219
= 16220 8
= 16219 1
+ 51 16165
+ 16154 16223
+ 532 353
+ 532 1
+ 51 16226
= 16225 16227
+ 14747 8
+ 14747 1
+ 5 16230
= 16229 16231
all 16232
spec 34 16154 2101
spec 16233 51 16234
spec 16228 16165 16235
+ 16165 51
+ 16154 16237
+ 16182 51
+ 532 16239
= 16240 16226
= 16239 1
+ 51 16164
+ 16154 16243
spec 16228 16164 16235
+ 16164 51
+ 16154 16246
+ 16181 51
+ 532 16248
= 16249 16226
= 16248 1
+ 51 16155
+ 16154 16252
spec 16228 16155 16235
+ 16155 51
+ 16154 16255
+ 533 51
+ 532 16257
= 16258 16226
+ 533 1
+ 1 533
= 16260 16261
spec 15 16155 2101
spec 16262 51 16263
refl 16256
law 16265
subst 16259 16255 16252 16264 16266
+ 16181 1
+ 532 16260
= 16268 16269
+ 14747 5
+ 16271 1
= 16272 16229
all 16273
spec 23 16154 2101
spec 16274 16155 16275
spec 16270 51 16276
subst 16251 16256 16253 16267 16277
subst 16251 16253 16243 16254 16278
refl 16247
law 16280
subst 16250 16246 16243 16279 16281
+ 16182 1
+ 532 16268
= 16283 16284
spec 16274 16164 16275
spec 16285 51 16286
subst 16242 16247 16244 16282 16287
subst 16242 16244 16223 16245 16288
refl 16238
law 16290
subst 16241 16237 16223 16289 16291
+ 16183 1
+ 532 16283
= 16293 16294
spec 16274 16165 16275
spec 16295 51 16296
subst 16222 16238 16224 16292 16297
subst 16222 16224 16214 16236 16298
refl 16218
law 16300
subst 16221 16217 16214 16299 16301
+ 16184 1
+ 5 16293
= 16303 16304
spec 22 16166 12744
spec 16305 51 16306
subst 16213 16218 16215 16302 16307
subst 16213 16215 16205 16216 16308
refl 16209
law 16310
subst 16212 16208 16205 16309 16311
+ 16185 1
+ 5 16303
= 16313 16314
spec 22 16167 12744
spec 16315 51 16316
subst 16204 16209 16206 16312 16317
subst 16204 16206 16196 16207 16318
refl 16200
law 16320
subst 16203 16199 16196 16319 16321
+ 16186 1
+ 5 16313
= 16323 16324
spec 22 16168 12744
spec 16325 51 16326
subst 16195 16200 16197 16322 16327
subst 16195 16197 16170 16198 16328
refl 16191
law 16330
subst 16194 16190 16170 16329 16331
+ 16187 1
+ 51 16323
= 16333 16334
spec 14797 16169 14798
spec 16335 51 16336
subst 16189 16191 16171 16332 16337
s 16170
= 1 16188
+ 16170 0
s 16341
+ 16187 0
s 16343
= 16344 193
add0 16170
law 16346
refl 16342
law 16348
subst 16345 16341 16170 16347 16349
addS 16170 0
law 16351
subst 16189 16342 16339 16350 16352
refl 16180
law 16354
subst 16340 16180 16339 16353 16355
= 16177 193
= 16176 1
+ 1 16154
+ 1 16359
+ 51 16360
* 353 16361
+ 5 532
+ 5 16363
+ 51 16364
* 12962 16365
= 16366 1
+ 1 16165
+ 16361 16368
+ 5 16182
+ 16365 16370
= 16371 1
+ 16360 16368
+ 51 16373
+ 16364 16370
+ 51 16375
= 16376 353
= 16375 1
+ 16359 16368
+ 1 16379
+ 16363 16370
+ 5 16381
= 16382 8
= 16381 1
+ 16154 16368
+ 1 16385
+ 532 16370
+ 5 16387
= 16388 8
+ 532 8
+ 5 16226
= 16390 16391
spec 16233 1 16234
spec 16392 16165 16393
refl 16386
law 16395
subst 16389 16385 16167 16394 16396
+ 16363 1
= 16398 16391
spec 22 16154 12744
spec 16399 16368 16400
subst 16384 16386 16168 16397 16401
refl 16380
law 16403
subst 16383 16379 16168 16402 16404
+ 16364 1
+ 5 16398
= 16406 16407
spec 22 16359 12744
spec 16408 16368 16409
subst 16378 16380 16169 16405 16410
refl 16374
law 16412
subst 16377 16373 16169 16411 16413
+ 16365 1
+ 51 16406
= 16415 16416
spec 14797 16360 14798
spec 16417 16368 16418
subst 16372 16374 16170 16414 16419
* 51 16361
* 1 16361
+ 16421 16422
* 51 16365
* 5 16365
+ 16424 16425
= 16426 1
+ 16361 16422
+ 16365 16425
= 16429 16415
= 16425 1
* 1 16360
+ 52 16432
* 5 16364
+ 12794 16434
= 16435 1
+ 1 16432
+ 5 16434
= 16438 8
= 16434 1
* 1 16359
+ 16154 16441
* 5 16363
+ 532 16443
= 16444 16226
* 5 8
+ 532 59
= 16446 16447
spec 73 1 12848
spec 16448 16154 16449
refl 16442
law 16451
subst 16445 16441 16164 16450 16452
spec 16448 16359 16449
subst 16440 16442 16165 16453 16454
refl 16437
law 16456
subst 16439 16432 16165 16455 16457
+ 1 16434
= 16435 16459
refl 16433
law 16461
subst 16460 52 1 12856 16462
subst 16436 16437 16368 16458 16463
spec 12863 16360 12864
subst 16431 16433 16368 16464 16465
refl 16428
law 16467
subst 16430 16422 16368 16466 16468
+ 1 16425
= 16426 16470
= 16424 1
* 51 16360
+ 14922 16473
* 51 16364
+ 14922 16475
= 16476 1
+ 51 16473
+ 51 16475
= 16479 353
= 16475 1
* 51 16359
+ 55 16482
* 51 16363
+ 218 16484
= 16485 1
+ 1 16482
+ 5 16484
= 16488 8
= 16484 1
* 51 16154
+ 55 16491
* 51 532
+ 218 16493
= 16494 1
+ 1 16491
+ 5 16493
= 16497 8
spec 56 16154 2101
refl 16496
law 16500
subst 16498 16491 16154 16499 16501
+ 1 16493
= 16494 16503
refl 16492
law 16505
subst 16504 55 1 13366 16506
subst 16495 16496 16359 16502 16507
spec 14264 1 14265
spec 14263 16154 16509
subst 16490 16492 16359 16508 16510
refl 16487
law 16512
subst 16489 16482 16359 16511 16513
+ 1 16484
= 16485 16515
refl 16483
law 16517
subst 16516 55 1 13366 16518
subst 16486 16487 16360 16514 16519
spec 14263 16359 16509
subst 16481 16483 16360 16520 16521
refl 16478
law 16523
subst 16480 16473 16360 16522 16524
+ 1 16475
= 16476 16526
refl 16474
law 16528
subst 16527 14922 51 14937 16529
subst 16477 16478 16361 16525 16530
spec 14944 16360 14945
subst 16472 16474 16361 16531 16532
refl 16423
law 16534
subst 16471 16421 16361 16533 16535
subst 16427 16428 16369 16469 16536
spec 12966 1 12967
spec 12965 16361 16538
subst 16367 16423 16369 16537 16539
subst 16367 16369 16170 16420 16540
* 353 16172
* 12962 16175
= 16543 12963
= 16175 1
* 353 353
* 12962 12962
= 16547 1
+ 353 16359
spec 14796 16359 15385
* 1 353
+ 14942 16551
* 51 12962
* 5 12962
+ 16553 16554
= 16555 1
+ 353 16551
+ 12962 16554
= 16558 14795
= 16554 1
+ 52 16154
+ 12794 532
+ 1 532
= 16562 16563
refl 16561
law 16565
subst 16564 52 1 12856 16566
spec 12863 1 12864
subst 16560 16561 16359 16567 16568
refl 16557
law 16570
subst 16559 16551 16359 16569 16571
+ 1 16554
= 16555 16573
= 16553 1
+ 14922 218
= 16576 1
+ 51 55
+ 51 218
= 16579 353
refl 16578
law 16581
subst 16580 55 1 13366 16582
+ 1 218
= 16576 16584
refl 14943
law 16586
subst 16585 14922 51 14937 16587
subst 16577 16578 353 16583 16588
spec 14944 1 14945
subst 16575 14943 353 16589 16590
refl 16552
law 16592
subst 16574 14942 353 16591 16593
subst 16556 16557 16549 16572 16594
spec 12965 353 16538
subst 16548 16552 16549 16595 16596
subst 16548 16549 16361 16550 16597
* 353 193
* 12962 6
= 16600 12963
refl 16599
law 16602
subst 16601 193 353 15407 16603
* 1 6
= 16175 16605
refl 16172
law 16607
subst 16606 193 353 15407 16608
subst 16545 16599 16546 16604 16609
subst 16545 16546 16361 16598 16610
refl 16542
law 16612
subst 16544 16172 16361 16611 16613
* 1 16175
= 16176 16615
refl 16173
law 16617
subst 16616 193 353 15407 16618
subst 16358 16542 16362 16614 16619
subst 16358 16362 16170 16541 16620
refl 16174
law 16622
subst 16357 16173 16170 16621 16623
subst 16179 16339 16180 16356 16624
subst 16179 16180 16171 16338 16625
subst 16178 16174 16171 16626 16623
+ 51 353
+ 51 16359
* 16628 16629
+ 51 12962
+ 51 16363
* 16631 16632
= 16633 1
+ 1 16368
+ 51 16635
+ 16629 16636
+ 5 16370
+ 51 16638
+ 16632 16639
= 16640 1
+ 16359 16636
+ 51 16642
+ 16363 16639
+ 51 16644
= 16645 353
= 16644 1
+ 16154 16636
+ 1 16648
+ 532 16639
+ 5 16650
= 16651 8
= 16650 1
+ 16154 16635
+ 51 16654
+ 532 16638
+ 51 16656
= 16657 353
= 16656 1
spec 16392 16368 16393
subst 16659 16386 16168 16397 16660
refl 16655
law 16662
subst 16658 16654 16168 16661 16663
spec 16228 16635 16235
subst 16653 16655 16196 16664 16665
refl 16649
law 16667
subst 16652 16648 16196 16666 16668
spec 16399 16636 16400
subst 16647 16649 16197 16669 16670
subst 16647 16197 16170 16198 16671
refl 16643
law 16673
subst 16646 16642 16170 16672 16674
+ 16632 1
+ 51 16398
= 16676 16677
spec 14797 16359 14798
spec 16678 16636 16679
subst 16641 16643 16171 16675 16680
* 51 16629
* 353 16629
+ 16682 16683
* 51 16632
* 12962 16632
+ 16685 16686
= 16687 1
+ 16629 16683
+ 16632 16686
= 16690 16676
= 16686 1
+ 1 16164
+ 16629 16693
+ 5 16181
+ 16632 16695
= 16696 1
+ 16359 16693
+ 51 16698
+ 16363 16695
+ 51 16700
= 16701 353
= 16700 1
+ 16154 16693
+ 1 16704
+ 532 16695
+ 5 16706
= 16707 8
spec 16392 16164 16393
refl 16705
law 16710
subst 16708 16704 16368 16709 16711
spec 16399 16693 16400
subst 16703 16705 16635 16712 16713
refl 16699
law 16715
subst 16702 16698 16635 16714 16716
spec 16678 16693 16679
subst 16697 16699 16636 16717 16718
* 1 16629
+ 16682 16720
* 5 16632
+ 16685 16722
= 16723 1
+ 16629 16720
+ 16632 16722
= 16726 16676
= 16722 1
+ 52 16441
+ 12794 16443
= 16730 1
+ 1 16441
+ 5 16443
= 16733 8
refl 16732
law 16735
subst 16734 16441 16164 16450 16736
+ 1 16443
= 16730 16738
refl 16729
law 16740
subst 16739 52 1 12856 16741
subst 16731 16732 16693 16737 16742
spec 12863 16359 12864
subst 16728 16729 16693 16743 16744
refl 16725
law 16746
subst 16727 16720 16693 16745 16747
+ 1 16722
= 16723 16749
= 16685 1
+ 14922 16482
+ 14922 16484
= 16753 1
+ 51 16482
+ 51 16484
= 16756 353
refl 16755
law 16758
subst 16757 16482 16359 16511 16759
= 16753 16515
refl 16752
law 16762
subst 16761 14922 51 14937 16763
subst 16754 16755 16629 16760 16764
spec 14944 16359 14945
subst 16751 16752 16629 16765 16766
refl 16721
law 16768
subst 16750 16682 16629 16767 16769
subst 16724 16725 16694 16748 16770
spec 12965 16629 16538
subst 16692 16721 16694 16771 16772
subst 16692 16694 16636 16719 16773
refl 16689
law 16775
subst 16691 16683 16636 16774 16776
+ 1 16686
= 16687 16778
refl 16684
law 16780
subst 16779 16682 16629 16767 16781
subst 16688 16689 16637 16777 16782
* 16631 1
+ 55 12963
= 16784 16785
spec 12966 353 12967
spec 16786 16629 16787
subst 16634 16684 16637 16783 16788
subst 16634 16637 16171 16681 16789
* 193 1
s 16791
* 16628 16792
* 16631 16161
= 16794 16784
= 16161 1
+ 16359 51
+ 16363 51
= 16798 1
+ 51 16154
+ 1 16800
spec 14296 16154 14298
+ 16154 51
+ 1 16803
+ 532 51
+ 5 16805
= 16806 8
= 16226 16563
spec 15 16154 2101
spec 16808 51 16809
refl 16804
law 16811
subst 16807 16803 16800 16810 16812
spec 16399 51 16400
subst 16799 16804 16801 16813 16814
subst 16799 16801 16629 16802 16815
s 16359
= 1 16798
+ 16359 0
s 16819
+ 16363 0
s 16821
= 16822 193
add0 16359
law 16824
refl 16820
law 16826
subst 16823 16819 16359 16825 16827
addS 16359 0
law 16829
subst 16799 16820 16817 16828 16830
refl 16797
law 16832
subst 16818 16797 16817 16831 16833
= 16161 193
= 16160 1
* 353 1
* 12962 5
= 16838 1
+ 55 16154
+ 218 532
= 16841 16563
refl 16840
law 16843
subst 16842 55 1 13366 16844
spec 12965 1 16538
subst 16839 16840 16359 16845 16846
= 16160 64
refl 16791
law 16849
subst 16848 193 353 15407 16850
subst 16836 16837 16359 16847 16851
refl 16792
law 16853
subst 16835 16791 16359 16852 16854
subst 16796 16817 16797 16834 16855
subst 16796 16797 16629 16816 16856
refl 16793
law 16858
subst 16795 16792 16629 16857 16859
* 1 16161
= 16162 16861
s 193
= 16159 1
+ 353 51
+ 12962 51
= 16866 1
+ 51 15389
+ 51 15358
= 16869 353
refl 16868
law 16871
subst 16870 15389 353 15391 16872
spec 14796 51 15385
subst 16867 16868 16628 16873 16874
s 353
= 1 16866
+ 353 0
s 16878
+ 12962 0
s 16880
= 16881 193
add0 353
law 16883
refl 16879
law 16885
subst 16882 16878 353 16884 16886
addS 353 0
law 16888
subst 16867 16879 16876 16887 16889
refl 16865
law 16891
subst 16877 16865 16876 16890 16892
= 16159 193
refl 16863
law 16895
subst 16894 193 353 15407 16896
subst 16864 16876 16865 16893 16897
subst 16864 16865 16628 16875 16898
* 16863 16792
refl 16900
law 16901
subst 16862 16863 16628 16899 16902
subst 16163 16793 16630 16860 16903
subst 16163 16630 16171 16790 16904
subst 16163 16171 16174 16627 16905
subst 16157 193 5 16158 16906
mp 16150 16151 16907
intro 16908
mp 16147 2101 16909
intro 16910
gen 16911
mp 196 16140 16912
intro 16913
dne 16914
intro 16915
gen 16916
mp 540 16138 16917
intro 16918
spec 198 1 2101
spec 7962 1 7963
mp 476 16921 2101
mp 7960 16922 8424
intro 16923
mp 192 16920 16924
intro 16925
gen 16926
mp 531 16919 16927
intro 16928
= 8 237
imp 16930 89
all 16931
imp 16932 89
imp 16933 515
imp 476 16934
all 16935
imp 16936 519
imp 16937 89
imp 16938 89
imp 476 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 527 16944
all 16945
= 8 0
imp 16947 89
all 16948
imp 16949 89
imp 16950 515
imp 476 16951
all 16952
imp 16953 200
imp 16954 89
imp 16955 89
imp 476 16956
imp 16957 89
imp 16958 89
all 16959
imp 16960 89
ind 527
= 59 168
imp 16963 89
all 16964
imp 16965 89
imp 16950 16966
imp 476 16967
all 16968
imp 102 89
imp 16969 16970
imp 16971 89
imp 16972 89
imp 357 16973
imp 16974 89
spec 16959 193 2101
mp 357 2101 15327
= 353 0
imp 16978 89
all 16979
imp 16980 89
spec 181 0 2101
imp 108 476
imp 472 16983
all 16984
spec 125 51 2101
spec 16985 1 16986
spec 16984 0 16987
mp 476 16988 2101
mp 16950 16989 2101
mp 16981 16982 16990
intro 16991
dne 16992
intro 16993
intro 16994
gen 16995
mp 16969 2101 16996
mp 102 16997 11391
intro 16998
mp 16972 16977 16999
intro 17000
mp 16975 16976 17001
intro 17002
mp 16961 16962 17003
= 8 418
imp 17005 89
all 17006
imp 17007 89
imp 17008 515
imp 476 17009
all 17010
imp 807 89
imp 17011 17012
imp 17013 89
imp 17014 89
imp 476 17015
imp 17016 89
imp 17017 89
all 17018
imp 17019 89
* 5 168
= 353 17021
imp 17022 89
all 17023
imp 17024 89
* 17 237
= 59 17026
imp 17027 89
all 17028
imp 17029 89
imp 16933 17030
imp 476 17031
all 17032
= 113 17021
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
imp 17033 17038
imp 17039 89
imp 17040 89
imp 17025 17041
imp 17042 89
spec 17018 16605 2101
= 353 168
imp 17045 89
all 17046
imp 17047 89
spec 483 1 2101
spec 482 6 17049
mp 476 17050 2101
spec 357 5 2101
mp 17048 17051 17052
mp 17025 2101 17053
= 1 168
imp 17055 89
= 70 112
imp 17057 89
all 17058
imp 17059 89
= 70 148
imp 17061 89
all 17062
imp 17063 89
imp 17060 17064
spec 496 1 2101
spec 495 5 17066
spec 17065 168 17067
imp 556 607
imp 476 17069
spec 17070 1 2101
mp 476 17071 2101
spec 498 17 4063
spec 209 168 4061
mp 16933 17074 2101
mp 17056 17075 2101
mp 362 17073 17076
mp 511 17072 17077
mp 515 17068 17078
mp 17030 2101 17079
intro 17080
= 64 17021
spec 17028 5 2101
= 14750 17026
subst 3352 1 168 2101 3450
* 1 237
= 363 17086
spec 66 168 2101
spec 17087 5 17088
subst 17084 168 1 17085 17089
mp 17082 17083 17090
intro 17091
mp 17030 2101 17092
intro 17093
mp 17056 17081 17094
intro 17095
dne 17096
intro 17097
intro 17098
gen 17099
mp 17033 2101 17100
= 8 17021
imp 17102 89
all 17103
imp 17104 89
spec 10572 1 10573
spec 12286 16605 17106
mp 121 17107 2101
spec 506 1 2101
spec 505 6 17109
mp 17048 17110 17052
mp 17105 17108 17111
mp 17037 17101 17112
intro 17113
mp 17040 17054 17114
intro 17115
mp 17043 17044 17116
intro 17117
intro 17118
mp 121 2101 2101
intro 17120
intro 17121
mp 520 2101 17122
intro 17123
dne 17124
mp 121 17119 17125
intro 17126
mp 518 2101 2101
intro 17128
intro 17129
mp 520 2101 17130
intro 17131
dne 17132
mp 518 17127 17133
intro 17134
mp 521 2101 2101
intro 17136
intro 17137
mp 523 2101 17138
intro 17139
dne 17140
mp 521 17135 17141
intro 17142
mp 523 2101 10749
intro 17144
dne 17145
mp 476 17143 17146
intro 17147
mp 524 17148 2101
mp 17020 2101 17149
intro 17150
gen 17151
mp 526 2101 17152
intro 17153
dne 17154
intro 17155
gen 17156
mp 16946 17004 17157
gen 17158
mp 529 16929 17159
intro 17160
+ 12797 1
= 17162 69
imp 17163 89
all 17164
imp 17165 89
= 25 12797
imp 17167 89
all 17168
imp 17169 89
= 113 13649
imp 17171 89
all 17172
imp 17173 89
+ 13649 1
= 17175 5
imp 17176 89
all 17177
imp 17178 89
imp 17179 121
imp 17174 17180
spec 12287 12794 12288
spec 17181 59 17182
= 5 12794
spec 12131 12794 12132
= 1 12797
refl 12794
law 17187
subst 17186 12794 5 12820 17188
mp 17184 17185 17189
mp 17170 17183 17190
= 17175 148
imp 17192 89
all 17193
imp 17194 89
imp 476 17195
imp 14462 17196
= 147 13660
imp 17198 89
all 17199
imp 17200 89
imp 108 17201
imp 12335 17202
all 17203
= 4550 112
imp 17205 89
all 17206
imp 17207 89
* 244 17
+ 17209 1
= 17210 148
imp 17211 89
all 17212
imp 17213 89
imp 108 17214
imp 17208 17215
all 17216
all 17217
spec 157 5 2101
spec 17218 5 17219
spec 17204 51 17220
spec 17197 1 17221
mp 10784 17222 10786
mp 476 17223 2101
mp 17166 17191 17224
intro 17225
gen 17226
gen 17227
mp 507 17161 17228
intro 17229
+ 15360 1
= 17231 15358
imp 17232 89
all 17233
imp 17234 89
= 13527 18
imp 17236 89
all 17237
imp 17238 89
imp 17239 12284
all 17240
spec 166 5 2101
spec 17241 1 17242
spec 164 51 17243
= 169 15358
imp 17245 89
all 17246
imp 17247 89
= 17231 168
imp 17249 89
all 17250
imp 17251 89
+ 13812 1
= 17253 237
imp 17254 89
all 17255
imp 17256 89
= 17253 5
imp 17258 89
all 17259
imp 17260 89
imp 3335 17261
imp 17257 17262
+ 12975 1
= 17264 17
imp 17265 89
all 17266
imp 17267 89
= 17264 5
imp 17269 89
all 17270
imp 17271 89
imp 108 17272
imp 17268 17273
all 17274
spec 125 15358 2101
spec 17275 6 17276
spec 17263 15389 17277
= 15358 6
imp 15362 17261
spec 110 15358 2101
spec 17280 6 17281
refl 6
law 17283
subst 17055 6 12962 15378 17284
subst 15362 12962 6 17285 15359
mp 17279 17282 17286
mp 17252 17278 17287
= 7 15358
imp 17289 89
all 17290
imp 17291 89
= 837 168
imp 17293 89
all 17294
imp 17295 89
imp 186 3335
imp 17296 17297
spec 10839 193 10840
spec 17298 15389 17299
mp 173 17300 2101
= 193 15389
imp 15388 186
spec 110 193 2101
spec 17303 15389 17304
subst 15392 15389 353 15391 15405
subst 15388 353 15389 17306 15407
mp 17302 17305 17307
mp 17292 17301 17308
mp 17248 17288 17309
mp 17235 17244 17310
intro 17311
gen 17312
gen 17313
mp 500 17230 17314
intro 17315
= 13307 541
imp 17317 89
all 17318
imp 17319 89
* 112 64
= 17321 69
spec 17318 64 2101
* 127 13459
= 17324 1
* 485 5
* 13660 17
= 17327 14750
refl 17326
law 17329
subst 17328 485 17 2101 17330
= 1 17327
spec 14168 1 14169
spec 13695 5 17333
subst 17332 17326 17321 17334 17330
subst 17325 17326 69 17331 17335
mp 17322 17323 17336
intro 17337
mp 17320 2101 17338
intro 17339
gen 17340
mp 488 2101 17341
intro 17342
dne 17343
intro 17344
gen 17345
gen 17346
gen 17347
mp 497 17316 17348
intro 17349
+ 14922 1
= 17351 69
imp 17352 89
all 17353
imp 17354 89
= 353 14922
imp 17356 89
all 17357
imp 17358 89
= 17351 5
imp 17360 89
all 17361
imp 17362 89
imp 17363 476
imp 17359 17364
spec 16985 14922 16986
spec 17365 59 17366
= 51 14922
= 51 1
imp 17369 476
spec 110 51 2101
spec 17370 14922 17371
= 1 14922
refl 14922
law 17374
subst 17373 14922 51 14937 17375
mp 17368 17372 17376
mp 17359 17367 17377
= 17351 148
imp 17379 89
all 17380
imp 17381 89
imp 476 17382
imp 669 17383
= 12354 13660
imp 17385 89
all 17386
imp 17387 89
imp 108 17388
imp 552 17389
all 17390
spec 12369 5 12370
spec 17391 51 17392
spec 17384 1 17393
mp 472 17394 2101
mp 476 17395 2101
mp 17355 17378 17396
intro 17397
intro 17398
gen 17399
gen 17400
mp 484 17350 17401
intro 17402
imp 10135 89
all 17404
imp 9298 89
all 17406
imp 17407 89
= 426 393
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 382 17413
imp 17414 89
imp 17415 89
all 17416
imp 17417 89
all 17418
spec 410 112 2101
spec 17419 17 17420
spec 17408 1 17421
imp 8811 89
imp 9716 89
all 17424
imp 702 89
all 17426
imp 17427 89
imp 11504 89
all 17429
imp 17430 89
all 17431
spec 410 127 2101
spec 17432 112 17433
spec 17428 17 17434
imp 1389 89
all 17436
imp 17437 89
imp 119 508
imp 17439 89
all 17440
imp 17441 89
spec 416 5 2101
spec 17442 1 17443
imp 4881 89
all 17445
imp 17446 89
spec 17445 1 2101
= 735 978
imp 17449 89
all 17450
imp 17451 89
+ 983 127
= 272 17453
imp 17454 89
all 17455
imp 17456 89
imp 17457 89
imp 17452 17458
imp 17459 89
imp 8335 89
= 13 112
imp 17461 17462
imp 17463 89
imp 1007 17464
imp 17465 89
imp 17466 89
imp 17460 17467
imp 17468 89
imp 17469 89
all 17470
imp 17471 89
spec 1387 17 2101
= 837 421
imp 17474 89
all 17475
imp 17476 89
+ 427 112
= 426 17478
imp 17479 89
all 17480
imp 17481 89
imp 17482 89
imp 17477 17483
imp 17484 89
imp 9594 413
imp 17486 89
imp 17487 89
imp 17485 17488
imp 17489 89
spec 17470 5 2101
mp 17485 2101 2101
mp 9594 2101 2101
mp 412 17493 2101
intro 17494
mp 17487 17492 17495
intro 17496
mp 17490 17491 17497
intro 17498
mp 17472 17473 17499
intro 17500
mp 1389 17448 17501
intro 17502
mp 17447 2101 17503
intro 17504
gen 17505
mp 414 17444 17506
intro 17507
dne 17508
mp 17438 2101 17509
intro 17510
gen 17511
mp 17425 17435 17512
intro 17513
dne 17514
mp 17423 2101 17515
intro 17516
gen 17517
mp 17405 17422 17518
intro 17519
dne 17520
gen 17521
gen 17522
gen 17523
gen 17524
mp 468 17403 17525
intro 17526
imp 1423 89
all 17528
imp 17529 89
spec 17528 1 2101
intro 2101
mp 412 17531 17532
intro 17533
mp 17530 2101 17534
intro 17535
gen 17536
mp 203 12129 17537
intro 17538
dne 17539
mp 415 2101 17540
intro 17541
mp 105 2101 2101
intro 17543
dne 17544
intro 17545
mp 412 17531 17546
intro 17547
mp 17530 2101 17548
intro 17549
gen 17550
mp 107 2101 17551
intro 17552
dne 17553
mp 415 2101 17554
intro 17555
mp 200 17542 17556
intro 17557
dne 17558
gen 17559
gen 17560
mp 417 17527 17561
intro 17562
imp 391 89
all 17564
= 11409 17
imp 17566 89
all 17567
imp 17568 89
imp 17569 89
imp 788 17570
imp 17571 89
imp 17572 89
all 17573
imp 17574 89
* 193 5
spec 375 17576 2101
spec 17575 17 17577
imp 796 89
all 17579
imp 17580 89
spec 17579 1 2101
imp 11416 796
* 573 1
+ 17584 5
= 17585 419
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
imp 9289 17590
imp 17591 89
imp 17592 9298
all 17593
= 384 426
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 382 17599
imp 17600 89
imp 17601 17415
all 17602
all 17603
spec 404 112 2101
spec 17604 17 17605
spec 17594 5 17606
spec 17583 1 17607
mp 391 17608 2101
mp 400 17582 17609
intro 17610
mp 17581 2101 17611
intro 17612
gen 17613
mp 17565 17578 17614
intro 17615
dne 17616
gen 17617
gen 17618
gen 17619
mp 411 17563 17620
intro 17621
mp 390 2101 11535
intro 17623
dne 17624
mp 382 2101 17625
mp 388 2101 2101
intro 17627
intro 17628
mp 390 2101 17629
intro 17630
dne 17631
spec 248 1 2101
= 1 11548
subst 17634 384 127 2101 11556
subst 6791 384 393 11557 17635
mp 394 17633 17636
intro 17637
mp 250 2101 17638
intro 17639
gen 17640
mp 387 17632 17641
intro 17642
dne 17643
mp 397 17626 17644
intro 17645
intro 17646
gen 17647
gen 17648
gen 17649
gen 17650
mp 405 17622 17651
intro 17652
= 364 168
imp 17654 89
all 17655
imp 17656 89
imp 17657 89
imp 362 17658
imp 17659 89
imp 17660 89
all 17661
imp 17662 89
imp 374 17663
all 17664
= 7 168
imp 17666 89
all 17667
imp 17668 89
+ 16141 5
= 17670 0
imp 17671 89
all 17672
imp 17673 89
imp 17674 89
imp 17669 17675
imp 17676 89
imp 17677 89
all 17678
imp 17679 89
ind 374
+ 58 0
= 17682 0
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
imp 357 17687
imp 17688 89
spec 17678 0 2101
* 193 0
+ 17691 0
= 17692 0
spec 17684 0 2101
* 6 0
+ 17695 0
= 17696 1
mul0 193
law 17698
add0 17691
law 17700
subst 17697 17691 0 17699 17701
mp 17693 17694 17702
intro 17703
mp 17686 16977 17704
intro 17705
mp 17689 17690 17706
intro 17707
mp 17680 17681 17708
+ 743 5
= 17710 237
imp 17711 89
all 17712
imp 17713 89
imp 17714 89
imp 3887 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
mp 368 2101 2101
intro 17721
intro 17722
mp 370 2101 17723
intro 17724
dne 17725
+ 11592 5
= 17727 418
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
imp 1246 17732
imp 17733 89
imp 17734 89
all 17735
imp 17736 89
= 6 237
imp 17738 89
s 168
+ 17740 1
= 17741 418
imp 17742 89
all 17743
imp 17744 89
+ 743 168
= 17746 237
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 17745 17751
imp 17752 89
spec 17735 6 2101
imp 15357 89
= 9747 5
imp 17756 89
all 17757
imp 17758 89
imp 17755 17759
imp 3335 17760
spec 210 6 2101
spec 17761 237 17762
mp 10792 17763 2101
mp 17739 17764 2101
mp 17745 2101 17765
+ 363 6
= 17767 168
spec 17748 1 2101
+ 740 168
= 17770 1
s 364
s 11578
= 17773 193
refl 17772
law 17775
subst 17774 364 17 2101 17776
addS 363 5
law 17778
subst 17771 17772 168 17777 17779
mp 17768 17769 17780
intro 17781
mp 17750 17766 17782
intro 17783
mp 17753 17754 17784
intro 17785
mp 17737 2101 17786
intro 17787
+ 743 0
= 17789 237
imp 17790 89
all 17791
imp 17792 89
imp 17793 89
imp 12343 17794
imp 17795 89
spec 17735 0 2101
spec 357 112 2101
mp 12343 2101 17798
* 237 193
+ 17800 0
= 17801 168
spec 17791 193 2101
+ 12020 0
= 17804 1
+ 363 237
= 11860 1
+ 64 1
+ 64 168
= 17808 17809
= 1 418
subst 17055 6 237 2101 17284
refl 237
law 17813
subst 17811 237 6 17812 17814
+ 58 6
refl 17816
law 17817
subst 17810 6 237 17815 17818
subst 17807 17767 168 17780 17819
mulS 237 1
law 17821
add0 17800
law 17823
subst 17805 17800 17806 17822 17824
subst 17805 17806 168 17820 17825
mp 17802 17803 17826
intro 17827
mp 17793 17799 17828
intro 17829
mp 17796 17797 17830
intro 17831
mp 17737 2101 17832
intro 17833
mp 17739 17788 17834
intro 17835
dne 17836
mp 17737 2101 17837
intro 17838
gen 17839
mp 367 17726 17840
intro 17841
dne 17842
intro 17843
mp 370 2101 11750
intro 17845
dne 17846
mp 362 17844 17847
mp 17720 2101 17848
intro 17849
gen 17850
mp 373 2101 17851
intro 17852
dne 17853
intro 17854
gen 17855
mp 17665 17709 17856
gen 17857
mp 376 17653 17858
intro 17859
imp 97 357
spec 175 0 2101
spec 17861 1 17862
mp 97 17863 3343
gen 17864
mp 358 17860 17865
intro 17866
= 51 225
imp 17868 89
all 17869
imp 17870 89
imp 17871 89
imp 223 17872
imp 17873 89
= 51 246
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
imp 243 17879
imp 17880 89
imp 2120 1381
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
all 17887
imp 17888 89
= 51 316
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
imp 314 17894
imp 17895 89
imp 17896 89
imp 17889 17897
imp 17898 89
imp 17899 89
imp 17881 17900
imp 17901 89
imp 17902 89
all 17903
imp 17904 89
imp 17905 89
all 17906
imp 17907 89
imp 236 17908
all 17909
imp 17910 89
imp 17874 17911
imp 17912 89
imp 17913 89
imp 17874 17914
imp 17915 89
imp 17916 89
all 17917
imp 17918 89
spec 347 51 2101
s 14922
= 217 17921
imp 17922 89
all 17923
imp 17924 89
* 1 17921
+ 17926 51
= 51 17927
imp 17928 89
all 17929
imp 17930 89
imp 17931 89
imp 17925 17932
imp 17933 89
* 237 51
s 17935
= 169 17936
imp 17937 89
all 17938
imp 17939 89
* 1 17936
+ 17941 17
= 51 17942
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
imp 17940 17947
imp 17948 89
* 308 51
s 17950
= 307 17951
imp 17952 89
all 17953
imp 17954 89
* 1 17951
+ 17956 69
= 51 17957
imp 17958 89
all 17959
imp 17960 89
imp 17961 89
imp 17955 17962
imp 17963 89
imp 17964 89
imp 1018 17965
imp 17966 89
imp 17967 89
imp 17949 17968
imp 17969 89
imp 17970 89
all 17971
imp 17972 89
imp 17973 89
all 17974
imp 17975 89
imp 236 17976
all 17977
imp 17978 89
imp 17934 17979
imp 17980 89
imp 17981 89
imp 17934 17982
imp 17983 89
spec 17917 51 2101
= 216 17921
= 216 1
= 217 5
imp 17988 89
all 17989
imp 17990 89
imp 17987 17991
spec 110 216 2101
spec 17992 17921 17993
+ 51 51
= 1 17921
= 17921 1
= 1 17995
= 17995 1
+ 51 0
s 18000
= 18001 193
add0 51
law 18003
refl 18001
law 18005
subst 18002 18000 51 18004 18006
addS 51 0
law 18008
subst 17999 18001 216 18007 18009
refl 17995
law 18011
subst 17998 17995 216 18010 18012
= 17921 193
refl 17921
law 18015
subst 18014 14922 51 14937 18016
subst 17997 216 17995 18013 18017
subst 17996 17921 17995 18018 18016
subst 17987 17995 17921 18019 18013
mp 17986 17994 18020
mp 17925 2101 18021
* 0 17921
+ 18023 51
= 51 18024
spec 17929 0 2101
= 1 18024
= 18024 1
+ 0 51
spec 3 51 2101
= 18024 15389
= 18023 1
* 0 17995
spec 49 17995 2101
= 18023 48
refl 18023
law 18036
subst 18035 17921 17995 18018 18037
subst 18032 18033 0 18034 18038
refl 18024
law 18040
subst 18031 18023 0 18039 18041
subst 18028 18029 51 18030 18042
subst 18027 18024 51 18043 18041
mp 18025 18026 18044
intro 18045
mp 17931 18022 18046
intro 18047
mp 17934 2101 18048
mp 17978 18049 3349
intro 18050
mp 17981 18049 18051
intro 18052
mp 17984 17985 18053
intro 18054
mp 17919 17920 18055
intro 18056
gen 18057
gen 18058
gen 18059
mp 352 17867 18060
intro 18061
spec 10839 1 10840
spec 3337 5 18063
spec 11196 1 11197
mp 108 18065 2101
mp 187 18066 2101
mp 186 18064 18067
mp 204 18068 2101
mp 10825 10826 18069
intro 18070
dne 18071
intro 18072
intro 18073
gen 18074
gen 18075
mp 215 18062 18076
intro 18077
mp 192 16920 2101
= 735 112
imp 18080 89
all 18081
imp 18082 89
spec 18081 1 2101
+ 418 5
= 18085 1
= 1 133
refl 135
law 18088
subst 18087 135 17 2101 18089
subst 4507 17 135 18090 4509
= 18085 128
+ 51 1433
+ 112 193
+ 127 6
= 1 18095
= 18095 1
+ 112 353
+ 127 12962
= 18099 1
+ 51 113
+ 51 8044
= 18102 353
spec 13200 1 13201
refl 18101
law 18105
subst 18103 113 1433 18104 18106
+ 127 353
+ 51 128
= 18108 18109
spec 13212 51 13213
spec 18110 1 18111
subst 18100 18101 18093 18107 18112
= 18095 128
refl 18094
law 18115
subst 18114 193 353 15407 18116
subst 18097 18098 18093 18113 18117
subst 18096 18094 18093 18118 18116
+ 13604 1
+ 12943 5
= 18121 1
+ 12943 1
= 18123 18109
spec 14797 112 14798
spec 18124 1 18125
subst 18122 18101 18093 18107 18126
= 18085 13
refl 837
law 18129
subst 18128 237 13604 13830 18130
subst 18086 18120 18093 18127 18131
subst 18086 18093 18094 18119 18132
subst 18092 193 5 16158 18133
subst 18086 135 17 18091 18134
mp 2148 18084 18135
intro 18136
mp 18083 2101 18137
intro 18138
gen 18139
mp 196 18079 18140
intro 18141
dne 18142
mp 2151 2101 18143
intro 18144
= 112 113
= 1 13816
refl 15364
law 18148
subst 18147 15364 17 15776 18149
subst 18146 0 1 8424 18150
subst 6055 25 5 2101 18151
mp 37 2101 18152
intro 18153
dne 18154
mp 2151 2101 18155
intro 18156
mp 192 18145 18157
intro 18158
dne 18159
mp 2151 2101 18160
intro 18161
gen 18162
mp 107 2101 18163
intro 18164
dne 18165
intro 18166
intro 18167
gen 18168
gen 18169
mp 211 18078 18170
intro 18171
imp 186 89
= 8 168
imp 18174 89
all 18175
imp 18176 89
imp 18173 18177
all 18178
imp 206 18179
all 18180
imp 97 89
imp 18182 16950
all 18183
ind 206
mp 97 2101 3343
intro 18186
dne 18187
intro 18188
gen 18189
mp 18184 18185 18190
= 25 237
imp 18192 89
all 18193
imp 18194 89
spec 175 1 2101
spec 174 17 18196
imp 17012 556
spec 18198 1 2101
= 735 6
imp 18200 89
all 18201
imp 18202 89
imp 807 18203
spec 175 17 2101
spec 18204 1 18205
mp 121 18206 2101
subst 9795 193 5 16158 18207
mp 2151 2101 18208
intro 18209
mp 519 18199 18210
mp 511 18197 18211
subst 17008 193 5 16158 18212
mp 18195 2101 18213
intro 18214
gen 18215
mp 196 18079 18216
intro 18217
dne 18218
mp 18177 2101 18219
intro 18220
spec 97 6 2101
subst 16933 0 1 8424 18222
mp 18177 2101 18223
intro 18224
mp 192 18221 18225
intro 18226
dne 18227
intro 18228
gen 18229
intro 18230
gen 18231
mp 18181 18191 18232
mp 207 18172 18233
intro 18234
= 193 0
imp 18236 89
= 6 193
imp 18238 89
all 18239
imp 18240 89
imp 18237 18241
imp 198 18242
all 18243
= 0 0
imp 18245 89
= 0 193
imp 18247 89
all 18248
imp 18249 89
imp 18246 18250
ind 198
mp 18245 2101 7986
intro 18253
dne 18254
intro 18255
mp 18251 18252 18256
= 193 193
spec 18239 1 2101
refl 193
law 18260
mp 18258 18259 18261
intro 18262
intro 18263
intro 18264
gen 18265
mp 18244 18257 18266
mp 199 18235 18267
intro 18268
mp 186 18064 2101
spec 110 1 2101
spec 109 5 18271
subst 8436 5 1 2101 8438
mp 3352 18272 18273
mp 204 18270 18274
mp 10825 10826 18275
intro 18276
intro 18277
gen 18278
gen 18279
mp 190 18269 18280
intro 18281
nz 1
law 18283
+ 5 193
= 18285 1475
+ 1 6
= 18287 1478
= 6 0
imp 18288 18289
+ 1 168
= 18291 13
= 168 5
imp 18292 18293
all 18294
spec 46 193 2101
spec 18295 0 18296
spec 18290 5 18297
+ 17 6
= 18299 1
= 1 15364
refl 1475
law 18302
subst 18301 1475 5 15368 18303
subst 15341 5 1475 18304 2101
+ 17 12962
= 18306 1
+ 17 353
= 18308 15351
spec 13053 51 13054
spec 18309 1 18310
subst 18307 14295 15338 15349 18311
= 18299 25
refl 18285
law 18314
subst 18313 193 353 15407 18315
subst 18300 14294 15338 18312 18316
subst 18300 15338 7 15383 18317
subst 18300 7 1475 18305 18318
mp 18286 18298 18319
mp 18236 18284 18320
mp 89 2101 18321
intro 18322
gen 18323
mp 179 2101 18324
intro 18325
dne 18326
intro 18327
gen 18328
mp 182 18282 18329
intro 18330
spec 17294 1 2101
+ 237 5
= 18333 193
subst 8323 25 5 2101 8325
subst 8436 5 25 18335 8438
= 18333 1
+ 51 42
s 25
s 135
= 1 18340
= 18340 1
+ 42 51
+ 1430 51
= 18344 1
+ 1 15342
spec 14296 17 14298
+ 1 15360
+ 5 13812
= 18349 8
refl 18348
law 18351
subst 18350 15360 15342 15771 18352
+ 1430 1
= 18354 13051
spec 22 17 12744
spec 18355 51 18356
subst 18345 18348 18346 18353 18357
subst 18345 18346 18338 18347 18358
s 42
= 1 18344
+ 42 0
s 18362
+ 1430 0
s 18364
= 18365 193
add0 42
law 18367
refl 18363
law 18369
subst 18366 18362 42 18368 18370
addS 42 0
law 18372
subst 18345 18363 18360 18371 18373
refl 18343
law 18375
subst 18361 18343 18360 18374 18376
= 18340 193
spec 10578 1 10579
refl 18339
law 18380
subst 18378 25 42 18379 18381
subst 18342 18360 18343 18377 18382
subst 18342 18343 18338 18359 18383
subst 18341 18339 18338 18384 18381
+ 13604 5
= 18386 1
+ 51 135
= 18388 353
refl 15351
law 18390
subst 18389 25 42 18379 18391
= 18120 18101
spec 14797 17 14798
spec 18393 1 18394
subst 18387 15351 18338 18392 18395
= 18333 13
refl 169
law 18398
subst 18397 168 15342 15786 18399
subst 18337 15350 18338 18396 18400
subst 18337 18338 18339 18385 18401
subst 18334 25 5 18336 18402
mp 170 18332 18403
intro 18404
mp 17296 2101 18405
intro 18406
gen 18407
mp 107 2101 18408
intro 18409
dne 18410
intro 18411
gen 18412
gen 18413
mp 176 18331 18414
intro 18415
+ 113 5
= 18417 18
= 13527 113
= 8044 112
imp 18419 18420
= 10256 8
= 10255 5
imp 18422 18423
all 18424
spec 40 113 2101
spec 18425 17 18426
spec 18421 5 18427
+ 8044 17
= 18429 1
+ 1 1430
+ 133 5
= 1 18432
= 18432 1
+ 8023 5
= 18435 1
+ 5 1433
spec 32 112 13069
+ 17 8044
= 18439 25
refl 13051
law 18441
subst 18440 113 1433 18104 18442
+ 8023 1
+ 17 128
= 18444 18445
spec 12701 112 12702
spec 18446 1 18447
subst 18436 13051 18437 18443 18448
subst 18436 18437 18431 18438 18449
= 18432 13
spec 13200 5 13201
refl 159
law 18453
subst 18451 135 1430 18452 18454
subst 18434 18354 18431 18450 18455
subst 18433 159 18431 18456 18454
+ 1433 5
+ 6019 17
= 18459 1
+ 1 135
+ 5 133
= 18462 8
refl 18461
law 18464
subst 18463 135 1430 18452 18465
+ 6019 1
= 18467 13221
spec 22 112 12744
spec 18468 5 18469
subst 18460 18461 18431 18466 18470
= 18429 42
refl 18417
law 18473
subst 18472 113 1433 18104 18474
subst 18430 18458 18431 18471 18475
subst 18430 18431 159 18457 18476
subst 18430 159 18 2101 18477
mp 18418 18428 18478
mp 114 8354 18479
intro 18480
mp 132 2101 18481
intro 18482
gen 18483
mp 162 2101 18484
intro 18485
dne 18486
intro 18487
gen 18488
gen 18489
gen 18490
mp 167 18416 18491
intro 18492
+ 8926 1
= 18494 146
imp 18495 89
all 18496
imp 18497 89
* 419 127
+ 18499 1
= 18500 8926
imp 18501 89
all 18502
imp 18503 89
+ 13435 13307
+ 8926 18505
= 18506 146
spec 18502 18505 2101
+ 13460 64
+ 18499 18509
= 18510 5877
= 1 12585
refl 651
law 18513
subst 18512 651 127 2101 18514
subst 5873 127 651 18515 5875
* 12585 5
+ 13460 18517
+ 18499 18518
* 12585 1
= 18519 18520
subst 4507 17 113 8375 4509
= 18519 1
+ 13435 13575
+ 12625 18524
+ 64 18525
* 651 113
* 12585 8044
= 1 18528
= 18528 1
* 6037 1433
+ 17 419
* 18532 6019
= 18533 1
+ 64 13435
+ 12625 13575
+ 18535 18536
+ 13459 13460
* 127 419
+ 12644 18539
+ 18538 18540
= 18541 1
+ 13435 18536
+ 64 18543
+ 13460 18540
+ 13459 18545
= 18546 13478
+ 13460 12671
+ 12644 14782
= 18548 18549
spec 15830 12625 15831
spec 18550 13575 18551
refl 18544
law 18553
subst 18547 18543 18525 18552 18554
+ 18538 1
+ 13459 14782
= 18556 18557
spec 13595 13435 13596
spec 18558 18536 18559
subst 18542 18544 18526 18555 18560
* 5 1433
* 244 1433
+ 18562 18563
* 17 6019
* 419 6019
+ 18565 18566
= 18567 1
+ 18535 18563
+ 18538 18566
= 18570 18556
= 18566 1
+ 12959 8926
+ 13280 18499
= 18574 1
+ 12625 8926
+ 12644 18499
= 18577 12671
spec 13287 112 13288
refl 18576
law 18580
subst 18578 8926 13575 18579 18581
+ 1 18499
= 18574 18583
refl 18573
law 18585
subst 18584 12959 12625 13289 18586
subst 18575 18576 18536 18582 18587
* 419 8
+ 13280 13286
= 18589 18590
* 426 8
* 426 5
+ 18593 15974
= 18592 18594
all 18595
spec 74 244 2101
spec 18596 1 18597
spec 18591 112 18598
subst 18572 18573 18536 18588 18599
refl 18569
law 18601
subst 18571 18563 18536 18600 18602
+ 1 18566
= 18567 18604
= 18565 1
+ 59 13435
+ 69 13460
= 18608 15650
refl 18607
law 18610
subst 18609 59 64 14842 18611
spec 12811 1 12812
spec 72 112 18613
subst 18606 18607 18535 18612 18614
refl 18564
law 18616
subst 18605 18562 18535 18615 18617
subst 18568 18569 18537 18603 18618
* 18532 1
+ 70 13286
= 18620 18621
* 135 1
+ 485 59
= 18623 18624
all 18625
spec 80 5 2101
spec 18626 244 18627
spec 18622 1433 18628
subst 18534 18564 18537 18619 18629
subst 18534 18537 18526 18561 18630
* 6037 113
* 18532 8044
= 18633 18620
refl 18632
law 18635
subst 18634 113 1433 18104 18636
* 1 8044
= 18528 18638
spec 12905 5 12906
refl 18527
law 18641
subst 18639 651 6037 18640 18642
subst 18530 18632 18531 18637 18643
subst 18530 18531 18526 18631 18644
subst 18529 18527 18526 18645 18642
+ 12625 13435
+ 64 18647
+ 13575 18648
+ 12644 13460
+ 13459 18650
+ 18539 18651
= 18652 1
+ 13575 18647
+ 64 18654
+ 18539 18650
+ 13459 18656
= 18657 13478
= 18656 1
+ 13575 13435
+ 12625 18660
+ 18539 13460
+ 12644 18662
= 18663 12671
+ 18539 1
+ 1 18539
= 18665 18666
spec 15 13575 2101
spec 18667 13435 18668
refl 18661
law 18670
subst 18664 18660 18524 18669 18671
+ 18539 12671
+ 12644 18665
= 18673 18674
* 244 426
+ 18676 8
+ 18676 1
+ 5 18678
= 18677 18679
all 18680
spec 34 13575 2101
spec 18681 12625 18682
spec 18675 13435 18683
subst 18659 18661 18525 18672 18684
refl 18655
law 18686
subst 18658 18654 18525 18685 18687
+ 18539 13478
+ 13459 18665
= 18689 18690
spec 18681 64 18682
spec 18691 18647 18692
subst 18653 18655 18526 18688 18693
* 651 1
+ 13435 18695
+ 13575 18696
+ 18539 18518
= 18698 18665
= 18518 1
+ 64 12625
+ 13435 18701
+ 13459 12644
+ 13460 18703
= 18704 1
+ 13435 12625
+ 64 18706
+ 13460 12644
+ 13459 18708
= 18709 13478
spec 15651 12625 15652
refl 18707
law 18712
subst 18710 18706 18647 18711 18713
+ 13460 13478
= 18715 18557
spec 15830 64 15831
spec 18716 12625 18717
subst 18705 18707 18648 18714 18718
= 18518 14782
= 18517 1
* 6037 1
* 18532 5
= 18723 1
+ 59 12959
+ 69 13280
= 18726 1
+ 64 12959
+ 13459 13280
= 18729 13478
refl 18728
law 18731
subst 18730 12959 12625 13289 18732
= 18726 13293
refl 18725
law 18735
subst 18734 59 64 14842 18736
subst 18727 18728 18701 18733 18737
spec 18622 1 18628
subst 18724 18725 18701 18738 18739
= 18517 64
refl 18695
law 18742
subst 18741 651 6037 18640 18743
subst 18721 18722 18701 18740 18744
refl 18696
law 18746
subst 18720 18695 18701 18745 18747
subst 18700 18702 18648 18719 18748
refl 18697
law 18750
subst 18699 18696 18648 18749 18751
+ 1 18518
= 18519 18753
+ 8926 18696
refl 18755
law 18756
subst 18754 8926 13575 18579 18757
subst 18523 18697 18649 18752 18758
subst 18523 18649 18526 18694 18759
subst 18523 18526 18527 18646 18760
subst 18521 113 17 18522 18761
subst 18511 651 127 18516 18762
mp 18507 18508 18763
intro 18764
mp 18504 2101 18765
intro 18766
gen 18767
mp 116 2101 18768
intro 18769
dne 18770
mp 18498 2101 18771
intro 18772
gen 18773
mp 131 2101 18774
intro 18775
dne 18776
intro 18777
intro 18778
gen 18779
gen 18780
gen 18781
gen 18782
mp 158 18493 18783
intro 18784
+ 244 112
+ 18786 1
= 18787 133
imp 18788 89
all 18789
imp 18790 89
+ 419 127
+ 18792 1
= 18793 18786
imp 18794 89
all 18795
imp 18796 89
+ 18786 8
= 18798 133
spec 18795 8 2101
+ 18792 18
= 18801 1433
+ 12585 1
= 18801 18803
= 18801 1
+ 5 8026
+ 1 18806
+ 651 113
+ 12585 8044
= 1 18809
= 18809 1
+ 6037 1433
+ 18532 6019
= 18813 1
+ 1 8026
+ 5 18815
spec 32 8026 13069
+ 244 1433
+ 5 18818
+ 419 6019
+ 17 18820
= 18821 25
= 18820 1
+ 1 18786
+ 5 18792
= 18825 8
spec 12905 112 12906
refl 18824
law 18828
subst 18826 18786 8026 18827 18829
+ 419 8
+ 5 4555
= 18831 18832
+ 426 8
+ 5 6718
= 18834 18835
all 18836
spec 34 244 2101
spec 18837 1 18838
spec 18833 112 18839
subst 18823 18824 18815 18830 18840
refl 18819
law 18842
subst 18822 18818 18815 18841 18843
+ 18532 1
+ 17 4555
= 18845 18846
spec 12701 244 12702
spec 18847 1433 18848
subst 18814 18819 18816 18844 18849
subst 18814 18816 18807 18817 18850
+ 6037 113
+ 18532 8044
= 18853 18845
refl 18852
law 18855
subst 18854 113 1433 18104 18856
+ 1 8044
= 18809 18858
refl 18808
law 18860
subst 18859 651 6037 18640 18861
subst 18811 18852 18812 18857 18862
subst 18811 18812 18807 18851 18863
subst 18810 18808 18807 18864 18861
+ 8026 13
+ 8032 289
= 18867 1
+ 1 6037
+ 112 18869
+ 5 18532
+ 127 18871
= 18872 1
+ 112 6037
+ 1 18874
+ 127 18532
+ 5 18876
= 18877 8
+ 127 25
= 18879 18445
spec 13212 5 13213
spec 18880 244 18881
refl 18875
law 18883
subst 18878 18874 18806 18882 18884
spec 13222 6037 13223
subst 18873 18875 18807 18885 18886
+ 244 13
+ 112 18888
+ 419 289
+ 127 18890
= 18891 128
= 18890 1
+ 1 651
+ 5 12585
= 18895 8
refl 18894
law 18897
subst 18896 651 6037 18640 18898
spec 18833 5 18839
subst 18893 18894 18869 18899 18900
refl 18889
law 18902
subst 18892 18888 18869 18901 18903
+ 8032 1
+ 127 4555
= 18905 18906
+ 651 1
= 18908 13209
all 18909
spec 23 112 2101
spec 18910 244 18911
spec 18907 13 18912
subst 18868 18889 18870 18904 18913
subst 18868 18870 18807 18887 18914
+ 8026 8
+ 8032 18
= 18917 18905
refl 18916
law 18919
subst 18918 8 13 13011 18920
+ 1 18
= 18801 18922
refl 18798
law 18924
subst 18923 18786 8026 18827 18925
subst 18805 18916 18866 18921 18926
subst 18805 18866 18807 18915 18927
subst 18805 18807 18808 18865 18928
subst 18804 113 17 18522 18929
subst 18802 651 127 18516 18930
mp 18799 18800 18931
intro 18932
mp 18797 2101 18933
intro 18934
gen 18935
mp 116 2101 18936
intro 18937
dne 18938
mp 18791 2101 18939
intro 18940
gen 18941
mp 131 2101 18942
intro 18943
dne 18944
intro 18945
intro 18946
gen 18947
gen 18948
gen 18949
gen 18950
mp 145 18785 18951
intro 18952
= 13220 17
spec 17206 8 2101
+ 244 18
= 18956 1
= 18956 13
= 1 10255
subst 18959 8044 112 2101 10400
subst 4008 112 8044 18960 6016
+ 1 6019
+ 10255 5
= 1 18963
= 18963 1
+ 8029 5
= 18966 1
+ 5 6022
spec 32 127 13069
+ 17 651
= 18970 25
spec 12976 1 12977
refl 13221
law 18973
subst 18971 128 6022 18972 18974
+ 8029 1
+ 17 4550
= 18976 18977
spec 12701 127 12702
spec 18978 1 18979
subst 18967 13221 18968 18975 18980
subst 18967 18968 18962 18969 18981
= 18963 13
spec 12976 5 12977
refl 13527
law 18985
subst 18983 8044 6019 18984 18986
subst 18965 18467 18962 18982 18987
subst 18964 13527 18962 18988 18986
+ 127 13
+ 244 289
= 18991 1
+ 5 10255
= 18993 8
refl 18858
law 18995
subst 18994 8044 6019 18984 18996
all 18833
spec 34 127 2101
spec 18998 1 18999
spec 13211 5 19000
subst 18992 18858 18962 18997 19001
= 18956 4550
refl 13220
law 19004
subst 19003 8 13 13011 19005
subst 18957 18990 18962 19002 19006
subst 18957 18962 13527 18989 19007
subst 18958 8044 112 18961 19008
subst 18957 113 17 18522 19009
mp 18954 18955 19010
intro 19011
mp 17208 2101 19012
intro 19013
gen 19014
mp 116 2101 19015
intro 19016
dne 19017
mp 12284 2101 19018
intro 19019
gen 19020
mp 116 2101 19021
intro 19022
dne 19023
intro 19024
intro 19025
gen 19026
gen 19027
gen 19028
mp 126 18953 19029
intro 19030
spec 106 0 2101
= 15364 1
subst 19033 5 1 2101 15368
mp 1476 19032 19034
intro 19035
intro 19036
gen 19037
gen 19038
mp 111 19031 19039
intro 19040
= 15389 193
spec 100 51 2101
= 1 6
subst 19044 193 353 15407 18261
subst 15393 353 193 19045 15391
mp 19042 19043 19046
intro 19047
gen 19048
mp 103 19041 19049
intro 19050
spec 95 1 2101
spec 3 1 2101
mp 3 19052 19053
intro 19054
gen 19055
mp 98 19051 19056
intro 19057
= 1478 1
spec 90 0 2101
mp 19059 19060 15397
intro 19061
gen 19062
mp 93 19058 19063
intro 19064
* 69 193
* 5 193
* 17 19067
= 19066 19068
imp 84 19069
all 19070
* 59 0
* 1 0
* 5 19073
= 19072 19074
ind 84
* 69 0
= 19077 1
* 5 0
* 17 0
= 19080 70
= 1 19079
mul0 1
law 19083
refl 19073
law 19085
subst 19082 19073 0 19084 19086
refl 19079
law 19088
subst 19081 0 19073 19087 19089
= 1 19080
subst 19091 19079 0 8426 19089
subst 7960 19079 19074 19090 19092
mul0 59
law 19094
subst 19078 0 19074 19093 19095
mp 19075 19076 19096
* 541 6
= 19098 1
+ 82 69
* 541 5
+ 19101 541
= 19102 1
+ 83 69
+ 16080 541
= 19105 1
+ 59 5
* 17 19107
+ 69 17
* 112 19109
= 19110 485
* 17 6
= 1 19112
mulS 5 1
law 19114
refl 19067
law 19116
subst 19113 19067 19107 19115 19117
refl 19108
law 19119
subst 19111 19107 19067 19118 19120
= 1 19110
+ 69 1
* 112 19123
+ 16080 485
= 19124 19125
spec 13663 59 13664
spec 19126 5 19127
subst 19122 19108 19104 19128 19120
subst 19106 19108 19068 19121 19129
= 19102 15147
refl 19100
law 19132
subst 19131 82 83 2101 19133
subst 19103 19104 19068 19130 19134
mulS 69 1
law 19136
subst 19099 19100 19068 19135 19137
intro 19138
gen 19139
mp 19071 19097 19140
gen 19141
gen 19142
mp 87 19065 19143
intro 19144
* 8321 5
= 19146 1
* 1 18
* 5 8321
= 19149 1
+ 14750 64
+ 13435 13459
= 19152 1
+ 70 64
+ 148 13459
+ 148 1
= 19155 19156
spec 66 1 2101
spec 65 5 19158
refl 19154
law 19160
subst 19157 64 59 19159 19161
+ 1 13459
= 19152 19163
spec 65 17 19158
refl 19151
law 19166
subst 19164 14750 70 19165 19167
subst 19153 19154 77 19162 19168
* 5 113
+ 13435 59
= 19170 19171
spec 73 17 12848
spec 19172 5 19173
subst 19150 19151 77 19169 19174
* 8321 1
* 1 8321
= 19176 19177
spec 66 18 2101
spec 19178 1 19179
subst 19147 19148 77 19175 19180
gen 19181
gen 19182
gen 19183
mp 81 19145 19184
intro 19185
* 17 18285
* 17 193
+ 69 19188
= 19187 19189
imp 72 19190
all 19191
* 5 1478
+ 59 19079
= 19193 19194
ind 72
* 17 1475
= 19197 1
= 69 1
+ 59 0
+ 69 0
= 19201 19123
refl 19200
law 19203
subst 19202 0 19079 19092 19204
= 1 19201
add0 59
law 19207
subst 19206 19200 59 19208 19204
subst 19199 19200 19194 19205 19209
= 19197 70
refl 19193
law 19212
subst 19211 1478 1 15397 19213
subst 19198 59 19194 19210 19214
mp 19195 19196 19215
* 112 18299
= 19217 1
* 17 9
s 18
* 112 19220
= 19221 1
+ 68 17
* 112 18
+ 19224 112
= 19225 1
+ 71 17
+ 541 148
+ 19228 112
= 19229 1
+ 70 17
+ 69 19231
+ 148 112
+ 541 19233
+ 541 1
= 19234 19235
* 112 6
= 1 19237
mulS 17 1
law 19239
refl 19188
law 19241
subst 19238 19188 19231 19240 19242
refl 19232
law 19244
subst 19236 19231 19188 19243 19245
+ 19228 1
+ 541 19156
= 19247 19248
+ 1019 5
+ 19250 1
+ 1019 8
= 19251 19252
all 19253
spec 23 69 2101
spec 19254 70 19255
spec 19249 17 19256
subst 19230 19232 19189 19246 19257
= 19225 1433
refl 19223
law 19260
subst 19259 68 71 2101 19261
subst 19226 19227 19189 19258 19262
mulS 17 8
law 19264
subst 19222 19223 19189 19263 19265
= 19217 485
addS 5 1
law 19268
refl 19187
law 19270
subst 19267 18285 9 19269 19271
subst 19218 19219 19189 19266 19272
intro 19273
gen 19274
mp 19192 19216 19275
gen 19276
gen 19277
mp 75 19186 19278
intro 19279
= 19067 17576
imp 65 19281
all 19282
= 19073 48
ind 65
= 19079 1
* 0 5
= 1 19287
refl 48
law 19289
subst 19288 48 0 8440 19290
subst 19286 0 48 19291 19084
mp 19284 19285 19292
= 19112 1
= 19109 1
+ 64 5
* 6 17
= 1 19297
spec 62 1 2101
spec 61 5 19299
refl 17576
law 19301
subst 19298 17576 19296 19300 19302
= 19109 42
refl 19107
law 19305
subst 19304 59 64 2101 19306
subst 19295 19296 17576 19303 19307
subst 19294 19107 17576 19308 19115
intro 19309
gen 19310
mp 19283 19293 19311
gen 19312
mp 67 19280 19313
intro 19314
* 6 193
+ 19067 193
= 19316 19317
imp 61 19318
all 19319
+ 19073 0
= 17691 19321
ind 61
= 17695 1
+ 19079 0
= 1 19325
add0 19073
law 19327
refl 19321
law 19329
subst 19326 19321 19073 19328 19330
subst 7960 19073 19321 19331 19087
subst 19324 0 19321 19332 17699
mp 19322 19323 19333
* 168 6
= 19335 1
+ 15615 168
= 19337 1
+ 60 6
+ 69 5
+ 19340 168
= 19341 1
+ 60 5
s 19343
+ 19340 17
s 19345
= 19346 1
+ 19107 1
s 19348
+ 19109 5
s 19350
= 19351 1
+ 19107 193
+ 19109 6
= 19354 18287
refl 19353
law 19356
subst 19355 19107 19067 19118 19357
= 1 19354
addS 19107 1
law 19360
subst 19359 19353 19349 19361 19357
subst 19352 19353 19317 19358 19362
= 19346 193
+ 19340 1
+ 19123 5
= 19365 19366
+ 634 1
+ 19235 5
= 19368 19369
all 19370
spec 29 59 2101
spec 19371 1 19372
spec 19367 5 19373
refl 19344
law 19375
subst 19364 19343 19348 19374 19376
subst 19347 19349 19317 19363 19377
addS 60 5
law 19379
subst 19342 19344 19317 19378 19380
= 19337 18291
subst 19382 58 60 2101 17818
subst 19338 19339 19317 19381 19383
mulS 6 1
law 19385
subst 19336 17816 19317 19384 19386
intro 19387
gen 19388
mp 19320 19334 19389
gen 19390
mp 63 19315 19391
intro 19392
* 51 193
= 19394 193
imp 56 19395
all 19396
* 51 0
= 19398 0
ind 56
mul0 51
law 19401
mp 19399 19400 19402
* 51 6
= 19404 1
+ 55 51
+ 218 51
= 19407 1
+ 55 0
s 19409
+ 218 0
s 19411
= 19412 1
s 55
= 219 193
refl 19414
law 19416
subst 19415 55 1 2101 19417
= 19412 193
add0 55
law 19420
refl 19410
law 19422
subst 19419 19409 55 19421 19423
subst 19413 19414 193 19418 19424
addS 55 0
law 19426
subst 19408 19410 193 19425 19427
mulS 51 1
law 19429
subst 19405 19406 193 19428 19430
intro 19431
gen 19432
mp 19397 19403 19433
mp 57 19393 19434
intro 19435
= 12794 1
+ 19073 1
+ 19079 5
= 19439 1
= 19439 13
refl 19438
law 19442
subst 19441 19073 0 19084 19443
subst 19440 2 1 19053 19444
mulS 1 0
law 19446
subst 19437 19438 1 19445 19447
gen 19448
mp 54 19436 19449
intro 19450
* 0 193
= 19452 0
imp 49 19453
all 19454
* 0 0
= 19456 0
ind 49
mul0 0
law 19459
mp 19457 19458 19460
* 0 6
= 19462 1
+ 48 0
+ 19287 0
= 19465 1
add0 48
law 19467
subst 19466 48 0 2101 19468
mulS 0 1
law 19470
subst 19463 19464 0 19469 19471
intro 19472
gen 19473
mp 19455 19461 19474
mp 50 19451 19475
intro 19476
= 113 25
imp 19478 5277
= 128 8
= 127 5
imp 19480 19481
all 19482
spec 40 17 2101
spec 19483 5 19484
spec 19479 1 19485
spec 14 5 15390
subst 1431 13 8 19487 2101
subst 8335 42 8 19488 18379
mp 36 19486 19489
intro 19490
gen 19491
gen 19492
gen 19493
mp 47 19477 19494
intro 19495
+ 17 193
= 19497 18285
imp 19498 37
imp 38 19499
all 19500
= 1475 1478
imp 19502 104
ind 38
subst 19033 1478 1 15397 2101
subst 4184 1475 1 19505 18304
intro 19506
mp 19503 19504 19507
= 18339 9
inj 25 8
law 19510
+ 112 6
= 19512 1
subst 19513 18285 9 19269 2101
= 1 19512
addS 17 1
law 19516
refl 19497
law 19518
subst 19515 19497 18339 19517 19519
subst 18342 19497 9 19514 19520
mp 19509 19511 19521
mp 36 2101 19522
intro 19523
intro 19524
gen 19525
mp 19501 19508 19526
gen 19527
gen 19528
mp 41 19496 19529
intro 19530
+ 112 18
= 19532 1
+ 8321 5
= 19534 1
+ 289 1
+ 17 112
+ 19537 1
= 19538 13505
spec 12701 17 12702
spec 19539 1 19540
= 19534 13
spec 10578 5 10579
refl 19
law 19544
subst 19542 18 289 19543 19545
subst 19535 19536 31 19541 19546
= 1 19534
+ 8321 1
= 19549 13504
spec 13529 5 13530
spec 19550 1 19551
subst 19548 19 20 19552 19545
subst 19533 19 31 19547 19553
gen 19554
gen 19555
gen 19556
mp 35 19531 19557
intro 19558
+ 17 13
+ 135 17
= 1 19561
spec 13529 1 13530
spec 12700 5 19563
refl 26
law 19565
subst 19562 26 19560 19564 19566
= 19532 113
refl 20
law 19569
subst 19568 8 13 13011 19570
subst 19533 19560 26 19567 19571
subst 19535 20 26 19572 19552
gen 19573
gen 19574
gen 19575
mp 30 19559 19576
intro 19577
+ 18 193
+ 17 18285
= 19579 19580
imp 21 19581
all 19582
+ 8 0
+ 5 1478
= 19584 19585
ind 21
+ 18 0
= 19588 1
= 1 1475
refl 1478
law 19591
subst 19590 1478 1 15397 19592
refl 8
law 19594
subst 8313 1 1478 19593 19595
add0 8
law 19597
subst 19589 8 19585 19596 19598
mp 19586 19587 19599
+ 8321 6
= 19601 1
s 19
s 19534
= 19604 1
s 20
s 19532
= 19607 1
+ 17 9
+ 112 19220
= 19610 113
= 1 18299
subst 19612 18285 9 19269 18315
refl 19609
law 19614
subst 19611 9 18285 19613 19615
= 1 19610
addS 17 8
law 19618
subst 19617 19609 19606 19619 19615
subst 19608 19609 19580 19616 19620
= 19604 193
refl 19603
law 19623
subst 19622 19 20 2101 19624
subst 19605 19606 19580 19621 19625
addS 18 1
law 19627
subst 19602 19603 19580 19626 19628
intro 19629
gen 19630
mp 19583 19600 19631
gen 19632
gen 19633
mp 24 19578 19634
intro 19635
= 18285 15333
imp 14 19637
all 19638
= 1478 2
ind 14
+ 0 5
= 1 19642
refl 2
law 19644
subst 19643 2 1 19053 19645
subst 1476 1 2 19646 15397
mp 19640 19641 19647
= 19220 1
s 13
= 1 15336
spec 11 1 2101
spec 10 5 19652
subst 19651 15333 19650 19653 15409
= 19220 193
refl 9
law 19656
subst 19655 8 13 2101 19657
subst 19649 19650 15333 19654 19658
subst 18300 9 15333 19659 19269
intro 19660
gen 19661
mp 19639 19648 19662
gen 19663
mp 16 19636 19664
intro 19665
+ 6 193
s 18285
= 19667 19668
imp 10 19669
all 19670
+ 193 0
= 19672 15394
ind 10
+ 6 0
= 19675 1
subst 18238 1 1478 19593 18261
add0 193
law 19678
subst 19676 193 15394 19677 19679
mp 19673 19674 19680
+ 168 6
= 19682 1
s 7
s 15339
= 19685 1
s 9
s 19220
= 19688 193
refl 19687
law 19690
subst 19689 9 18285 19613 19691
= 19685 193
refl 19684
law 19694
subst 19693 7 9 2101 19695
subst 19686 19687 19668 19692 19696
addS 6 1
law 19698
subst 19683 19684 19668 19697 19699
intro 19700
gen 19701
mp 19671 19681 19702
gen 19703
mp 12 19666 19704
intro 19705
+ 0 193
= 19707 193
imp 3 19708
all 19709
+ 0 0
= 19711 0
ind 3
add0 0
law 19714
mp 19712 19713 19715
+ 0 6
= 19717 1
s 2
s 19642
= 19720 193
refl 19719
law 19722
subst 19721 2 1 2101 19723
addS 0 1
law 19725
subst 19718 19719 193 19724 19726
intro 19727
gen 19728
mp 19710 19716 19729
mp 4 19706 19730"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)) → False)) → False) → False)) → False) → (((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n3 = 0) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n5) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)) → False)) → False) → False)) → False) → (((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n6) * n1))) + n15)))) ∧ ((((n14 + n13) = n15) → False) → ((n15 + n13) = n14)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n13))))))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n8))))))))))))))) → (((n3 = 0) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n5)) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n4) * n1))) + n6)))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n7)))) ∧ ((((n6 + 0) = n7) → False) → ((n7 + 0) = n6)))))) → False))))))))))) :=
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
