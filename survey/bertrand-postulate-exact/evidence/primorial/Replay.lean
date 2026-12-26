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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n4
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
v n5
* 3 13
+ 19 1
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
v n2
s 28
+ 29 3
s 5
* 31 11
s 32
= 30 33
imp 34 7
all 35
imp 36 7
* 3 33
+ 38 28
= 18 39
imp 40 7
all 41
imp 42 7
imp 43 7
imp 37 44
imp 45 7
+ 31 3
v n6
= 47 48
imp 49 7
all 50
imp 51 7
v n7
* 31 53
s 54
= 30 55
imp 56 7
all 57
imp 58 7
v n8
* 3 55
+ 61 28
= 60 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 59 67
imp 68 7
v n1
s 70
+ 71 3
s 31
* 73 53
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 3 75
+ 80 70
= 60 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
= 4 31
imp 89 7
all 90
imp 91 7
* 70 3
s 11
= 93 94
imp 95 7
all 96
imp 97 7
= 3 1
imp 99 7
= 3 31
imp 100 101
imp 98 102
all 103
imp 104 7
imp 92 105
imp 106 7
* 70 29
= 3 108
imp 107 109
imp 107 7
= 3 70
imp 111 112
imp 113 7
imp 110 114
imp 115 7
imp 88 116
imp 69 117
imp 52 118
all 119
all 120
all 121
* 1 70
s 123
= 4 124
imp 125 7
all 126
imp 127 7
* 3 124
+ 129 1
= 28 130
imp 131 7
all 132
imp 133 7
imp 134 7
imp 128 135
imp 136 7
= 30 53
imp 138 7
all 139
imp 140 7
* 29 5
s 142
= 72 143
imp 144 7
all 145
imp 146 7
* 3 143
+ 148 70
= 11 149
imp 150 7
all 151
imp 152 7
imp 153 7
imp 147 154
imp 155 7
s 2
s 157
* 70 158
s 159
+ 160 3
s 29
* 162 5
s 163
= 161 164
imp 165 7
all 166
imp 167 7
* 3 164
+ 169 159
= 11 170
imp 171 7
all 172
imp 173 7
imp 174 7
imp 168 175
imp 176 7
imp 156 177
imp 141 178
all 179
all 180
s 18
* 182 70
s 183
= 47 184
imp 185 7
all 186
imp 187 7
* 3 184
+ 189 5
= 28 190
imp 191 7
all 192
imp 193 7
imp 194 7
imp 188 195
imp 196 7
imp 197 7
imp 181 198
imp 199 7
imp 200 7
imp 137 201
imp 202 7
imp 203 7
all 204
imp 205 7
imp 206 7
all 207
imp 208 7
+ 28 3
= 210 70
imp 211 7
all 212
imp 213 7
imp 209 214
imp 122 215
imp 46 216
imp 27 217
imp 10 218
all 219
all 220
all 221
all 222
all 223"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
* 72 0
* 20 62
= 85 86
all 87
all 88
all 89
= 62 8
bot
imp 91 92
all 93
imp 94 92
all 95
= 58 8
imp 97 92
all 98
imp 99 92
all 100
= 62 1
imp 102 92
all 103
imp 104 92
all 105
= 11 8
imp 107 92
all 108
imp 109 92
all 110
= 5 8
imp 112 92
all 113
imp 114 92
all 115
= 28 21
imp 117 92
all 118
imp 119 92
all 120
all 121
= 11 9
imp 123 92
all 124
imp 125 92
all 126
= 8 0
= 28 8
imp 129 92
all 130
imp 131 92
imp 128 132
all 133
all 134
v n3
+ 136 0
= 137 20
imp 138 92
all 139
imp 140 92
= 137 8
imp 142 92
all 143
imp 144 92
imp 132 145
imp 141 146
all 147
all 148
all 149
v n4
+ 151 0
= 152 136
imp 153 92
all 154
imp 155 92
+ 151 20
+ 157 0
+ 136 8
= 158 159
imp 160 92
all 161
imp 162 92
imp 132 163
imp 156 164
all 165
all 166
all 167
all 168
* 151 20
+ 170 0
* 136 8
= 171 172
imp 173 92
all 174
imp 175 92
imp 132 176
imp 156 177
all 178
all 179
all 180
all 181
+ 159 0
= 183 21
imp 184 92
all 185
imp 186 92
imp 187 141
all 188
all 189
all 190
s 20
+ 192 0
= 193 9
imp 194 92
all 195
imp 196 92
imp 132 197
all 198
all 199
= 10 8
imp 201 92
all 202
imp 203 92
imp 204 92
all 205
= 193 8
imp 207 92
all 208
imp 209 92
imp 128 92
imp 210 211
all 212
all 213
= 0 1
imp 215 92
s 0
= 8 217
imp 218 92
all 219
imp 220 92
imp 216 221
all 222
imp 132 92
= 11 20
imp 225 92
all 226
imp 227 92
imp 224 228
all 229
all 230
imp 211 210
imp 132 232
all 233
all 234
imp 228 128
imp 132 236
all 237
all 238
= 11 1
imp 240 215
all 241
all 242
* 20 217
* 8 217
= 244 245
imp 246 40
imp 141 247
all 248
all 249
all 250
all 247
all 252
all 253
+ 54 0
= 255 9
imp 256 92
all 257
imp 258 92
all 259
s 136
= 10 261
imp 262 92
all 263
imp 264 92
* 261 0
+ 266 8
= 267 20
imp 268 92
all 269
imp 270 92
imp 271 92
imp 265 272
imp 273 92
imp 274 92
all 275
imp 276 92
all 277
all 278
* 192 136
s 280
= 10 281
imp 282 92
all 283
imp 284 92
* 281 0
+ 286 8
= 287 151
imp 288 92
all 289
imp 290 92
imp 291 92
imp 285 292
imp 293 92
* 0 281
+ 295 8
= 151 296
imp 297 92
all 298
imp 299 92
imp 300 92
imp 285 301
imp 302 92
imp 294 303
all 304
all 305
all 306
all 307
imp 303 92
all 309
imp 310 92
all 311
all 312
all 313
s 54
+ 315 0
= 316 54
imp 317 92
all 318
imp 319 92
= 62 54
imp 321 92
all 322
imp 323 92
= 0 54
imp 325 92
imp 326 325
imp 324 327
all 328
imp 329 92
imp 320 330
imp 331 92
imp 332 92
* 1 1
+ 334 0
= 335 1
imp 336 92
all 337
imp 338 92
* 54 54
= 255 340
imp 341 92
all 342
imp 343 92
imp 344 92
imp 339 345
imp 346 92
= 10 20
imp 348 92
all 349
imp 350 92
imp 224 351
all 352
all 353
imp 210 92
imp 355 228
all 356
all 357
* 8 8
s 359
+ 360 0
* 9 9
= 361 362
imp 363 92
all 364
imp 365 92
all 366
+ 359 0
= 368 359
imp 369 92
all 370
imp 371 92
imp 366 92
imp 372 373
imp 374 92
all 375
= 368 20
imp 377 92
all 378
imp 379 92
= 193 362
imp 381 92
all 382
imp 383 92
imp 384 92
imp 380 385
imp 386 92
= 368 261
imp 388 92
all 389
imp 390 92
s 261
+ 392 0
= 393 362
imp 394 92
all 395
imp 396 92
imp 397 92
imp 391 398
imp 399 92
imp 400 92
all 401
imp 402 92
imp 387 403
all 404
all 405
imp 387 92
all 407
imp 408 92
all 409
= 73 8
imp 411 92
all 412
imp 413 92
= 8 54
imp 415 92
= 316 8
imp 417 92
all 418
imp 419 92
= 62 20
imp 421 92
all 422
imp 423 92
= 0 8
imp 326 425
imp 424 426
all 427
imp 428 92
imp 420 429
imp 430 92
imp 431 92
imp 211 432
imp 416 433
imp 414 434
all 435
all 436
= 316 20
imp 438 92
all 439
imp 440 92
imp 210 432
imp 441 442
imp 414 443
all 444
all 445
s 151
+ 447 0
= 448 136
imp 449 92
all 450
imp 451 92
= 255 20
imp 453 92
all 454
imp 455 92
s 170
+ 457 0
= 458 172
imp 459 92
all 460
imp 461 92
imp 132 462
imp 456 463
imp 452 464
all 465
all 466
all 467
all 468
= 10 359
imp 470 92
all 471
imp 472 92
imp 420 473
all 474
imp 387 351
imp 441 476
all 477
all 478
all 476
imp 420 480
all 481
imp 425 92
imp 483 92
imp 326 484
imp 485 92
imp 486 92
imp 424 487
imp 488 92
imp 489 92
all 490
imp 491 92
imp 432 492
imp 420 493
all 494
= 51 8
imp 496 92
all 497
imp 498 92
imp 499 215
all 500
= 8 1
imp 502 92
imp 216 503
imp 414 504
all 505
all 506
= 255 8
imp 508 92
all 509
imp 510 92
= 28 72
imp 512 92
all 513
imp 514 92
imp 511 515
all 516
all 517
imp 216 132
imp 414 519
all 520
all 521
imp 351 92
imp 420 523
imp 524 92
imp 525 92
imp 424 526
imp 527 92
imp 528 92
all 529
imp 530 92
imp 432 531
imp 420 532
all 533
* 20 20
+ 535 0
= 536 136
imp 537 92
all 538
imp 539 92
= 368 136
imp 541 92
all 542
imp 543 92
+ 261 0
= 545 362
imp 546 92
all 547
imp 548 92
imp 549 92
imp 544 550
imp 551 92
imp 552 132
imp 540 553
all 554
all 555
all 556
all 553
imp 424 92
imp 558 559
imp 420 560
all 561
imp 562 92
imp 420 563
imp 564 92
imp 431 565
imp 565 431
imp 567 92
imp 566 568
imp 569 92
all 570
= 62 136
imp 572 92
all 573
imp 574 92
imp 575 92
imp 228 576
imp 420 577
all 578
= 0 20
imp 326 580
imp 575 581
all 582
imp 583 92
imp 441 584
imp 585 92
imp 579 586
imp 384 587
imp 441 588
all 589
all 590
= 316 315
imp 592 92
all 593
imp 594 92
= 62 315
imp 596 92
all 597
imp 598 92
= 0 315
imp 326 600
imp 599 601
all 602
imp 603 92
imp 595 604
imp 605 92
imp 197 132
all 607
all 608
imp 511 221
all 610
= 10 136
imp 612 92
all 613
imp 614 92
+ 72 0
= 616 136
imp 617 92
imp 615 618
imp 619 92
imp 620 92
all 621
imp 622 92
imp 623 92
all 624
imp 625 92
imp 511 626
all 627
all 628
= 20 1
imp 630 502
= 255 136
imp 632 92
all 633
imp 634 92
= 10 151
imp 636 92
all 637
imp 638 92
* 136 20
+ 640 0
= 641 151
imp 642 92
imp 639 643
imp 644 92
imp 645 92
all 646
imp 647 92
imp 635 648
imp 649 92
imp 631 650
imp 651 92
imp 620 652
all 653
all 654
all 655
all 656
imp 502 215
imp 456 623
imp 659 92
imp 658 660
imp 661 92
imp 662 92
all 663
imp 664 92
all 665
all 666
= 0 136
imp 630 668
* 136 0
+ 670 8
= 671 151
imp 672 92
all 673
imp 674 92
imp 675 92
imp 615 676
imp 677 92
imp 635 678
imp 679 92
imp 669 680
imp 681 92
imp 620 682
all 683
all 684
all 685
all 686
imp 502 580
+ 73 8
= 689 136
imp 690 92
all 691
imp 692 92
imp 693 92
imp 351 694
imp 695 92
imp 456 696
imp 697 92
imp 688 698
imp 699 92
imp 700 92
all 701
imp 702 92
all 703
all 704
= 315 1
imp 706 425
= 255 315
imp 708 92
all 709
imp 710 92
= 10 315
imp 712 92
all 713
imp 714 92
* 315 0
+ 716 8
= 717 20
imp 718 92
all 719
imp 720 92
imp 721 92
imp 715 722
imp 723 92
imp 711 724
imp 725 92
imp 707 726
imp 727 92
imp 216 325
imp 728 729
all 730
all 731
v n5
s 733
= 448 734
imp 735 92
all 736
imp 737 92
* 447 8
+ 739 136
= 740 733
* 447 0
+ 742 20
= 743 733
imp 744 228
imp 741 745
imp 738 746
all 747
all 748
all 749
all 750
all 751
all 752
= 545 733
imp 754 92
all 755
imp 756 92
* 151 136
+ 758 20
= 759 733
imp 760 92
imp 757 761
imp 762 92
= 10 733
imp 764 92
all 765
imp 766 92
* 151 8
+ 768 0
= 769 733
imp 770 92
imp 767 771
imp 772 92
= 136 8
= 20 0
imp 775 92
imp 774 776
imp 777 92
imp 773 778
imp 763 779
all 780
all 781
all 782
all 783
all 784
all 785
imp 682 620
imp 652 787
imp 635 788
all 789
all 790
all 791
all 792
imp 682 617
imp 652 794
all 795
all 796
all 797
all 798
= 8 716
imp 800 92
+ 716 54
= 8 802
imp 801 803
imp 804 92
all 805
imp 806 92
all 807
* 54 8
s 809
= 316 810
imp 811 92
all 812
imp 813 92
* 0 810
+ 815 54
= 20 816
imp 817 92
all 818
imp 819 92
imp 820 92
imp 814 821
imp 822 92
= 193 1
imp 824 92
all 825
imp 826 92
* 8 733
s 828
+ 829 0
s 192
* 831 136
s 832
= 830 833
imp 834 92
all 835
imp 836 92
* 0 833
+ 838 828
= 151 839
imp 840 92
all 841
imp 842 92
imp 843 92
imp 837 844
imp 845 92
imp 303 846
imp 827 847
all 848
all 849
imp 823 92
imp 850 851
imp 852 92
imp 853 92
imp 823 854
imp 855 92
imp 856 92
all 857
imp 858 92
imp 859 92
all 860
imp 861 92
all 862
= 255 72
imp 864 92
all 865
imp 866 92
imp 511 867
imp 456 868
all 869
all 870
= 670 20
imp 872 92
all 873
imp 874 92
= 670 72
imp 876 92
all 877
imp 878 92
imp 875 879
all 880
all 881
all 882
= 11 136
imp 884 92
all 885
imp 886 92
imp 887 424
imp 511 888
all 889
imp 145 92
imp 890 891
imp 892 92
imp 893 92
imp 511 894
imp 895 92
imp 896 92
all 897
imp 898 92
all 899
all 900
* 8 359
s 902
= 61 903
imp 904 92
all 905
imp 906 92
imp 511 907
all 908
* 640 62
* 172 73
= 910 911
all 912
all 913
all 914
all 915
= 255 151
imp 917 92
all 918
imp 919 92
= 11 151
imp 921 92
all 922
imp 923 92
= 62 733
imp 925 92
all 926
imp 927 92
imp 924 928
imp 511 929
all 930
= 28 136
imp 932 92
all 933
imp 934 92
* 192 733
s 936
* 937 8
* 261 733
s 939
* 940 0
s 941
= 938 942
imp 943 92
all 944
imp 945 92
imp 946 92
all 947
imp 948 92
imp 351 949
imp 935 950
imp 931 951
imp 920 952
all 953
all 954
all 955
all 956
s 73
* 8 958
+ 959 0
* 20 960
s 961
s 72
* 963 958
= 962 964
all 965
all 966
all 967
imp 228 575
imp 511 969
all 970
* 9 151
s 972
* 973 0
* 261 151
s 975
* 976 20
s 977
= 974 978
imp 979 92
all 980
imp 981 92
imp 615 982
all 983
imp 984 92
all 985
imp 986 92
imp 971 987
imp 456 988
all 989
all 990
s 266
+ 640 8
* 992 993
+ 20 994
* 0 993
+ 996 20
* 997 261
+ 998 8
= 995 999
all 1000
all 1001
all 1002
all 1003
= 193 976
imp 1005 92
all 1006
imp 1007 92
* 0 976
+ 1009 20
= 733 1010
imp 1011 92
all 1012
imp 1013 92
imp 1014 92
imp 1008 1015
imp 1016 92
* 976 0
= 1018 8
imp 1019 92
all 1020
imp 1021 92
+ 733 8
= 1023 1010
imp 1024 92
all 1025
imp 1026 92
imp 1027 92
imp 1008 1028
imp 1029 92
imp 1022 1030
imp 1017 1031
all 1032
all 1033
all 1034
all 1035
all 1036
= 62 151
imp 1038 92
all 1039
imp 1040 92
imp 887 1041
imp 511 1042
all 1043
= 8 1010
imp 1045 92
all 1046
imp 1047 92
imp 1048 92
imp 1008 1049
imp 1050 92
= 193 733
imp 1052 92
all 1053
imp 1054 92
v n6
* 192 1056
s 1057
= 10 1058
imp 1059 92
all 1060
imp 1061 92
v n7
* 0 1058
+ 1064 8
= 1063 1065
imp 1066 92
all 1067
imp 1068 92
imp 1069 92
imp 1062 1070
imp 1071 92
= 136 1065
imp 1073 92
all 1074
imp 1075 92
imp 1076 92
imp 1062 1077
imp 1078 92
imp 1072 1079
imp 1055 1080
all 1081
all 1082
imp 1083 92
imp 1051 1084
imp 1085 92
imp 1086 92
all 1087
imp 1088 92
imp 887 1089
imp 1044 1090
imp 635 1091
all 1092
all 1093
all 1094
all 1095
imp 303 924
all 1097
all 1098
all 1099
all 1100
= 193 261
imp 1102 92
all 1103
imp 1104 92
+ 266 20
= 1106 151
imp 1107 92
all 1108
imp 1109 92
imp 1110 92
imp 1105 1111
imp 1112 92
= 267 151
imp 1114 92
all 1115
imp 1116 92
imp 1117 92
imp 265 1118
imp 1119 92
imp 1120 128
imp 1113 1121
all 1122
all 1123
all 1124
all 1125
imp 303 294
all 1127
all 1128
all 1129
all 1130
= 10 976
imp 1132 92
all 1133
imp 1134 92
+ 1009 8
= 733 1136
imp 1137 92
all 1138
imp 1139 92
imp 1140 92
imp 1135 1141
imp 1142 92
imp 1143 128
imp 1017 1144
all 1145
all 1146
all 1147
all 1148
all 1149
= 152 8
imp 1151 92
all 1152
imp 1153 92
* 192 151
s 1155
= 10 1156
imp 1157 92
all 1158
imp 1159 92
* 0 1156
+ 1161 8
= 136 1162
imp 1163 92
all 1164
imp 1165 92
imp 1166 92
imp 1160 1167
imp 1168 92
imp 1072 1169
imp 1055 1170
all 1171
all 1172
imp 1173 92
all 1174
imp 1175 92
imp 1154 1176
imp 890 1177
imp 511 1178
all 1179
all 1180
all 1181
all 1182
s 739
= 545 1184
imp 1185 92
all 1186
imp 1187 92
* 0 1184
+ 1189 136
= 20 1190
imp 1191 92
all 1192
imp 1193 92
imp 1194 92
imp 1188 1195
imp 1196 92
= 193 1056
imp 1198 92
all 1199
imp 1200 92
* 192 1063
s 1202
= 10 1203
imp 1204 92
all 1205
imp 1206 92
v n8
* 0 1203
+ 1209 8
= 1208 1210
imp 1211 92
all 1212
imp 1213 92
imp 1214 92
imp 1207 1215
imp 1216 92
imp 1217 303
imp 1201 1218
all 1219
all 1220
imp 1221 92
imp 1197 1222
imp 1223 92
imp 1224 92
all 1225
imp 1226 92
imp 1227 92
all 1228
imp 1229 92
all 1230
all 1231
all 1232
all 1233
* 192 1208
s 1235
= 10 1236
imp 1237 92
all 1238
imp 1239 92
v n9
* 0 1236
+ 1242 8
= 1241 1243
imp 1244 92
all 1245
imp 1246 92
imp 1247 92
imp 1240 1248
imp 1249 92
imp 1250 1072
imp 1055 1251
all 1252
all 1253
= 193 136
imp 1255 92
all 1256
imp 1257 92
= 733 1162
imp 1259 92
all 1260
imp 1261 92
imp 1262 92
imp 1160 1263
imp 1264 92
imp 1265 1072
imp 1258 1266
imp 1254 1267
all 1268
all 1269
all 1270
all 1271
all 1272
all 1273
all 1274
* 8 1063
s 1276
+ 1277 0
= 1278 833
imp 1279 92
all 1280
imp 1281 92
+ 838 1276
= 151 1283
imp 1284 92
all 1285
imp 1286 92
imp 1287 92
imp 1282 1288
imp 1289 92
imp 303 1290
imp 1201 1291
all 1292
all 1293
imp 1197 92
imp 1294 1295
imp 1296 92
imp 1297 92
imp 823 1298
imp 1299 92
imp 1300 92
all 1301
imp 1302 92
imp 1303 92
all 1304
imp 1305 92
s 1056
= 193 1307
imp 1308 92
all 1309
imp 1310 92
imp 1311 1291
all 1312
all 1313
* 136 733
s 1315
+ 1316 0
s 447
* 1318 8
s 1319
= 1317 1320
imp 1321 92
all 1322
imp 1323 92
* 0 1320
+ 1325 1315
= 20 1326
imp 1327 92
all 1328
imp 1329 92
imp 1330 92
imp 1324 1331
imp 1332 92
imp 1333 92
imp 1314 1334
imp 1335 92
imp 1336 92
imp 823 1337
imp 1338 92
imp 1339 92
all 1340
imp 1341 92
imp 1342 92
all 1343
imp 1344 92
imp 1306 1345
all 1346
all 1347
all 1348
imp 1306 92
all 1350
imp 1351 92
all 1352
all 1353
* 8 1056
s 1355
+ 1356 0
= 1357 833
imp 1358 92
all 1359
imp 1360 92
+ 838 1355
= 151 1362
imp 1363 92
all 1364
imp 1365 92
imp 1366 92
imp 1361 1367
imp 1368 92
imp 303 1369
imp 827 1370
all 1371
all 1372
= 545 810
imp 1374 92
all 1375
imp 1376 92
+ 815 136
= 20 1378
imp 1379 92
all 1380
imp 1381 92
imp 1382 92
imp 1377 1383
imp 1384 92
imp 1385 92
imp 1373 1386
imp 1387 92
imp 1388 92
imp 823 1389
imp 1390 92
imp 1391 92
all 1392
imp 1393 92
imp 1394 92
all 1395
imp 1396 92
imp 1397 325
all 1398
all 1399
= 545 1320
imp 1401 92
all 1402
imp 1403 92
+ 1325 136
= 20 1405
imp 1406 92
all 1407
imp 1408 92
imp 1409 92
imp 1404 1410
imp 1411 92
imp 1412 92
imp 1314 1413
imp 1414 92
imp 1415 92
imp 823 1416
imp 1417 92
imp 1418 92
all 1419
imp 1420 92
imp 1421 92
all 1422
imp 1423 92
= 193 1063
imp 1425 92
all 1426
imp 1427 92
* 8 1208
s 1429
+ 1430 0
= 1431 833
imp 1432 92
all 1433
imp 1434 92
+ 838 1429
= 151 1436
imp 1437 92
all 1438
imp 1439 92
imp 1440 92
imp 1435 1441
imp 1442 92
imp 303 1443
imp 1428 1444
all 1445
all 1446
* 734 8
s 1448
= 545 1449
imp 1450 92
all 1451
imp 1452 92
* 0 1449
+ 1454 136
= 20 1455
imp 1456 92
all 1457
imp 1458 92
imp 1459 92
imp 1453 1460
imp 1461 92
imp 1462 92
imp 1447 1463
imp 1464 92
imp 1465 92
imp 823 1466
imp 1467 92
imp 1468 92
all 1469
imp 1470 92
imp 1471 92
all 1472
imp 1473 92
* 0 136
= 8 1475
imp 1476 92
imp 1474 1477
imp 1478 92
imp 1479 92
all 1480
imp 1481 92
imp 1424 1482
all 1483
all 1484
all 1485
= 448 1449
imp 1487 92
all 1488
imp 1489 92
+ 1454 151
= 20 1491
imp 1492 92
all 1493
imp 1494 92
imp 1495 92
imp 1490 1496
imp 1497 92
imp 1498 92
imp 1447 1499
imp 1500 92
imp 1501 92
imp 823 1502
imp 1503 92
imp 1504 92
all 1505
imp 1506 92
imp 1507 92
all 1508
imp 1509 92
imp 1474 128
imp 1510 1511
all 1512
all 1513
all 1514
all 1515
* 8 1241
s 1517
+ 1518 0
= 1519 833
imp 1520 92
all 1521
imp 1522 92
+ 838 1517
= 151 1524
imp 1525 92
all 1526
imp 1527 92
imp 1528 92
imp 1523 1529
imp 1530 92
imp 303 1531
imp 1201 1532
all 1533
all 1534
imp 1535 1295
imp 1536 92
imp 1537 92
imp 823 1538
imp 1539 92
imp 1540 92
all 1541
imp 1542 92
imp 1543 92
all 1544
imp 1545 92
+ 1208 1056
= 193 1547
imp 1548 92
all 1549
imp 1550 92
imp 1551 1532
all 1552
all 1553
* 733 136
s 1555
+ 1556 0
+ 1056 151
s 1558
* 1559 8
s 1560
= 1557 1561
imp 1562 92
all 1563
imp 1564 92
* 0 1561
+ 1566 1555
= 20 1567
imp 1568 92
all 1569
imp 1570 92
imp 1571 92
imp 1565 1572
imp 1573 92
imp 1574 92
imp 1554 1575
imp 1576 92
imp 1577 92
imp 823 1578
imp 1579 92
imp 1580 92
all 1581
imp 1582 92
imp 1583 92
all 1584
imp 1585 92
imp 1546 1586
all 1587
all 1588
imp 1306 1589
all 1590
all 1591
all 1592
= 1 1
imp 210 1594
+ 151 136
= 1596 733
v n10
= 193 1598
imp 1599 92
all 1600
imp 1601 92
* 192 8
s 1603
+ 1604 0
= 1605 833
imp 1606 92
all 1607
imp 1608 92
+ 838 1603
= 151 1610
imp 1611 92
all 1612
imp 1613 92
imp 1614 92
imp 1609 1615
imp 1616 92
imp 303 1617
imp 1602 1618
all 1619
all 1620
+ 734 0
s 1208
* 1623 8
s 1624
= 1622 1625
imp 1626 92
all 1627
imp 1628 92
* 0 1625
+ 1630 733
= 20 1631
imp 1632 92
all 1633
imp 1634 92
imp 1635 92
imp 1629 1636
imp 1637 92
imp 1638 92
imp 1621 1639
imp 1640 92
imp 1641 92
imp 823 1642
imp 1643 92
imp 1644 92
all 1645
imp 1646 92
imp 1647 92
all 1648
imp 1649 92
= 193 1241
imp 1651 92
all 1652
imp 1653 92
imp 1654 1618
all 1655
all 1656
s 1063
* 1658 8
s 1659
= 448 1660
imp 1661 92
all 1662
imp 1663 92
* 0 1660
+ 1665 151
= 20 1666
imp 1667 92
all 1668
imp 1669 92
imp 1670 92
imp 1664 1671
imp 1672 92
imp 1673 92
imp 1657 1674
imp 1675 92
imp 1676 92
imp 823 1677
imp 1678 92
imp 1679 92
all 1680
imp 1681 92
imp 1682 92
all 1683
imp 1684 92
= 193 1208
imp 1686 92
all 1687
imp 1688 92
imp 1689 1618
all 1690
all 1691
* 1307 8
s 1693
= 545 1694
imp 1695 92
all 1696
imp 1697 92
* 0 1694
+ 1699 136
= 20 1700
imp 1701 92
all 1702
imp 1703 92
imp 1704 92
imp 1698 1705
imp 1706 92
imp 1707 92
imp 1692 1708
imp 1709 92
imp 1710 92
imp 823 1711
imp 1712 92
imp 1713 92
all 1714
imp 1715 92
imp 1716 92
all 1717
imp 1718 92
* 62 1
= 1720 20
imp 1721 92
imp 1719 1722
imp 1723 92
imp 1724 92
imp 1685 1725
imp 1726 92
imp 1727 92
imp 1650 1728
imp 1729 92
imp 1730 92
imp 1597 1731
imp 1732 92
imp 1733 92
all 1734
imp 1735 92
imp 1736 92
all 1737
imp 1738 92
imp 1739 92
all 1740
imp 1741 92
imp 1742 92
all 1743
imp 1744 92
imp 228 1745
imp 1746 92
imp 1595 1747
imp 1748 92
imp 210 1749
all 1750
all 1751
imp 827 1618
all 1753
all 1754
imp 1755 851
imp 1756 92
imp 1757 92
imp 823 1758
imp 1759 92
imp 1760 92
all 1761
imp 1762 92
imp 1763 92
all 1764
imp 1765 92
imp 1201 1618
all 1767
all 1768
imp 1769 1295
imp 1770 92
imp 1771 92
imp 823 1772
imp 1773 92
imp 1774 92
all 1775
imp 1776 92
imp 1777 92
all 1778
imp 1779 92
imp 1311 1618
all 1781
all 1782
* 447 136
s 1784
+ 1785 0
= 1786 1320
imp 1787 92
all 1788
imp 1789 92
+ 1325 1784
= 20 1791
imp 1792 92
all 1793
imp 1794 92
imp 1795 92
imp 1790 1796
imp 1797 92
imp 1798 92
imp 1783 1799
imp 1800 92
imp 1801 92
imp 823 1802
imp 1803 92
imp 1804 92
all 1805
imp 1806 92
imp 1807 92
all 1808
imp 1809 92
imp 1780 1810
all 1811
all 1812
imp 1780 92
all 1814
imp 1815 92
all 1816
+ 733 136
= 1818 1056
v n11
= 193 1820
imp 1821 92
all 1822
imp 1823 92
imp 1824 1618
all 1825
all 1826
s 1241
* 1828 8
s 1829
= 1622 1830
imp 1831 92
all 1832
imp 1833 92
* 0 1830
+ 1835 733
= 20 1836
imp 1837 92
all 1838
imp 1839 92
imp 1840 92
imp 1834 1841
imp 1842 92
imp 1843 92
imp 1827 1844
imp 1845 92
imp 1846 92
imp 823 1847
imp 1848 92
imp 1849 92
all 1850
imp 1851 92
imp 1852 92
all 1853
imp 1854 92
= 448 1625
imp 1856 92
all 1857
imp 1858 92
+ 1630 151
= 20 1860
imp 1861 92
all 1862
imp 1863 92
imp 1864 92
imp 1859 1865
imp 1866 92
imp 1867 92
imp 1621 1868
imp 1869 92
imp 1870 92
imp 823 1871
imp 1872 92
imp 1873 92
all 1874
imp 1875 92
imp 1876 92
all 1877
imp 1878 92
* 62 151
= 1880 20
+ 1658 0
= 1882 1056
imp 1883 92
all 1884
imp 1885 92
= 151 1
imp 1886 1887
+ 1056 0
= 1889 1063
imp 1890 92
all 1891
imp 1892 92
+ 1241 136
= 1894 1598
v n15
= 193 1896
imp 1897 92
all 1898
imp 1899 92
imp 1900 1618
all 1901
all 1902
v n13
s 1904
* 1905 8
s 1906
= 1622 1907
imp 1908 92
all 1909
imp 1910 92
* 0 1907
+ 1912 733
= 20 1913
imp 1914 92
all 1915
imp 1916 92
imp 1917 92
imp 1911 1918
imp 1919 92
imp 1920 92
imp 1903 1921
imp 1922 92
imp 1923 92
imp 823 1924
imp 1925 92
imp 1926 92
all 1927
imp 1928 92
imp 1929 92
all 1930
imp 1931 92
v n14
= 193 1933
imp 1934 92
all 1935
imp 1936 92
imp 1937 1618
all 1938
all 1939
v n12
s 1941
* 1942 8
s 1943
= 448 1944
imp 1945 92
all 1946
imp 1947 92
* 0 1944
+ 1949 151
= 20 1950
imp 1951 92
all 1952
imp 1953 92
imp 1954 92
imp 1948 1955
imp 1956 92
imp 1957 92
imp 1940 1958
imp 1959 92
imp 1960 92
imp 823 1961
imp 1962 92
imp 1963 92
all 1964
imp 1965 92
imp 1966 92
all 1967
imp 1968 92
* 62 1208
= 1970 20
imp 1971 92
imp 1719 1972
imp 1973 92
imp 1974 92
imp 1969 1975
imp 1976 92
imp 1977 92
imp 1932 1978
imp 1979 92
imp 1980 92
imp 1895 1981
imp 1982 92
imp 1983 92
all 1984
imp 1985 92
imp 1986 92
all 1987
imp 1988 92
imp 1989 92
all 1990
imp 1991 92
imp 1992 92
all 1993
imp 1994 92
imp 1893 1995
imp 1996 92
imp 1888 1997
imp 1998 92
imp 1881 1999
imp 1719 2000
imp 1879 2001
imp 1855 2002
imp 1819 2003
all 2004
all 2005
all 2006
all 2007
all 2008
all 2009
all 2010
= 10 1
imp 2012 92
all 2013
imp 2014 92
= 54 1
imp 2015 2016
+ 1 136
= 2018 151
= 1622 1660
imp 2020 92
all 2021
imp 2022 92
+ 1665 733
= 20 2024
imp 2025 92
all 2026
imp 2027 92
imp 2028 92
imp 2023 2029
imp 2030 92
imp 2031 92
imp 1657 2032
imp 2033 92
imp 2034 92
imp 823 2035
imp 2036 92
imp 2037 92
all 2038
imp 2039 92
imp 2040 92
all 2041
imp 2042 92
= 448 810
imp 2044 92
all 2045
imp 2046 92
+ 815 151
= 20 2048
imp 2049 92
all 2050
imp 2051 92
imp 2052 92
imp 2047 2053
imp 2054 92
imp 2055 92
imp 1755 2056
imp 2057 92
imp 2058 92
imp 823 2059
imp 2060 92
imp 2061 92
all 2062
imp 2063 92
imp 2064 92
all 2065
imp 2066 92
* 62 54
= 2068 20
imp 2069 92
imp 1719 2070
imp 2071 92
imp 2072 92
imp 2067 2073
imp 2074 92
imp 2075 92
imp 2043 2076
imp 2077 92
imp 2078 92
imp 2019 2079
imp 2080 92
imp 2081 92
all 2082
imp 2083 92
imp 2084 92
all 2085
imp 2086 92
imp 2087 92
all 2088
imp 2089 92
imp 2090 92
all 2091
imp 2092 92
imp 115 2093
imp 2094 92
imp 2017 2095
imp 2096 92
all 2097
imp 1755 1386
imp 2099 92
imp 2100 92
imp 823 2101
imp 2102 92
imp 2103 92
all 2104
imp 2105 92
imp 2106 92
all 2107
imp 2108 92
imp 2109 325
all 2110
imp 1783 1413
imp 2112 92
imp 2113 92
imp 823 2114
imp 2115 92
imp 2116 92
all 2117
imp 2118 92
imp 2119 92
all 2120
imp 2121 92
imp 1428 1618
all 2123
all 2124
imp 2125 1463
imp 2126 92
imp 2127 92
imp 823 2128
imp 2129 92
imp 2130 92
all 2131
imp 2132 92
imp 2133 92
all 2134
imp 2135 92
* 192 0
= 8 2137
imp 2138 92
imp 2136 2139
imp 2140 92
imp 2141 92
all 2142
imp 2143 92
imp 2122 2144
all 2145
all 2146
imp 2125 1499
imp 2148 92
imp 2149 92
imp 823 2150
imp 2151 92
imp 2152 92
all 2153
imp 2154 92
imp 2155 92
all 2156
imp 2157 92
imp 2136 128
imp 2158 2159
all 2160
all 2161
all 2162
imp 1719 1881
imp 1879 2164
imp 1855 2165
imp 1819 2166
imp 1999 2167
all 2168
all 2169
all 2170
all 2171
all 2172
all 2173
all 2174
+ 261 20
= 2176 151
= 1622 151
imp 2178 92
all 2179
imp 2180 92
imp 2181 502
= 152 733
imp 2183 92
all 2184
imp 2185 92
+ 1063 136
= 2187 1208
= 193 1904
imp 2189 92
all 2190
imp 2191 92
imp 2192 1618
all 2193
all 2194
s 1820
* 2196 8
s 2197
= 1622 2198
imp 2199 92
all 2200
imp 2201 92
* 0 2198
+ 2203 733
= 20 2204
imp 2205 92
all 2206
imp 2207 92
imp 2208 92
imp 2202 2209
imp 2210 92
imp 2211 92
imp 2195 2212
imp 2213 92
imp 2214 92
imp 823 2215
imp 2216 92
imp 2217 92
all 2218
imp 2219 92
imp 2220 92
all 2221
imp 2222 92
= 193 1941
imp 2224 92
all 2225
imp 2226 92
imp 2227 1618
all 2228
all 2229
s 1598
* 2231 8
s 2232
= 448 2233
imp 2234 92
all 2235
imp 2236 92
* 0 2233
+ 2238 151
= 20 2239
imp 2240 92
all 2241
imp 2242 92
imp 2243 92
imp 2237 2244
imp 2245 92
imp 2246 92
imp 2230 2247
imp 2248 92
imp 2249 92
imp 823 2250
imp 2251 92
imp 2252 92
all 2253
imp 2254 92
imp 2255 92
all 2256
imp 2257 92
* 62 733
= 2259 20
imp 2260 92
imp 1719 2261
imp 2262 92
imp 2263 92
imp 2258 2264
imp 2265 92
imp 2266 92
imp 2223 2267
imp 2268 92
imp 2269 92
imp 2188 2270
imp 2271 92
imp 2272 92
all 2273
imp 2274 92
imp 2275 92
all 2276
imp 2277 92
imp 2278 92
all 2279
imp 2280 92
imp 2281 92
all 2282
imp 2283 92
imp 2186 2284
imp 2285 92
imp 2182 2286
imp 2287 92
= 1622 447
imp 2289 92
all 2290
imp 2291 92
imp 2292 215
= 448 733
imp 2294 92
all 2295
imp 2296 92
+ 1658 136
= 2298 1208
= 193 1942
imp 2300 92
all 2301
imp 2302 92
imp 2303 1618
all 2304
all 2305
s 2231
* 2307 8
s 2308
= 448 2309
imp 2310 92
all 2311
imp 2312 92
* 0 2309
+ 2314 151
= 20 2315
imp 2316 92
all 2317
imp 2318 92
imp 2319 92
imp 2313 2320
imp 2321 92
imp 2322 92
imp 2306 2323
imp 2324 92
imp 2325 92
imp 823 2326
imp 2327 92
imp 2328 92
all 2329
imp 2330 92
imp 2331 92
all 2332
imp 2333 92
imp 1881 92
imp 1719 2335
imp 2336 92
imp 2337 92
imp 2334 2338
imp 2339 92
imp 2340 92
imp 2223 2341
imp 2342 92
imp 2343 92
imp 2299 2344
imp 2345 92
imp 2346 92
all 2347
imp 2348 92
imp 2349 92
all 2350
imp 2351 92
imp 2352 92
all 2353
imp 2354 92
imp 2355 92
all 2356
imp 2357 92
imp 2297 2358
imp 2359 92
imp 2293 2360
imp 2361 92
s 734
+ 2363 0
= 2364 447
imp 2365 92
all 2366
imp 2367 92
imp 2368 240
= 2298 1623
= 193 1905
imp 2371 92
all 2372
imp 2373 92
imp 2374 1618
all 2375
all 2376
s 2196
* 2378 8
s 2379
= 1622 2380
imp 2381 92
all 2382
imp 2383 92
* 0 2380
+ 2385 733
= 20 2386
imp 2387 92
all 2388
imp 2389 92
imp 2390 92
imp 2384 2391
imp 2392 92
imp 2393 92
imp 2377 2394
imp 2395 92
imp 2396 92
imp 823 2397
imp 2398 92
imp 2399 92
all 2400
imp 2401 92
imp 2402 92
all 2403
imp 2404 92
+ 733 151
* 62 2406
= 2407 20
imp 2408 92
imp 1719 2409
imp 2410 92
imp 2411 92
imp 2334 2412
imp 2413 92
imp 2414 92
imp 2405 2415
imp 2416 92
imp 2417 92
imp 2370 2418
imp 2419 92
imp 2420 92
all 2421
imp 2422 92
imp 2423 92
all 2424
imp 2425 92
imp 2426 92
all 2427
imp 2428 92
imp 2429 92
all 2430
imp 2431 92
imp 738 2432
imp 2433 92
imp 2369 2434
imp 2435 92
imp 2362 2436
imp 2288 2437
imp 2177 2438
all 2439
all 2440
all 2441
all 2442
all 2443
imp 1780 511
all 2445
all 2446
= 545 20
imp 2448 92
all 2449
imp 2450 92
imp 2451 215
imp 1879 2338
imp 2453 92
imp 2454 92
imp 1855 2455
imp 2456 92
imp 2457 92
imp 1819 2458
imp 2459 92
imp 2460 92
all 2461
imp 2462 92
imp 2463 92
all 2464
imp 2465 92
imp 2466 92
all 2467
imp 2468 92
imp 2469 92
all 2470
imp 2471 92
imp 935 2472
imp 2473 92
imp 2452 2474
imp 2475 92
imp 2476 215
imp 2451 2477
all 2478
all 2479
all 2480
imp 452 502
= 137 151
imp 2483 92
all 2484
imp 2485 92
+ 1056 136
= 2487 1063
= 1622 2233
imp 2489 92
all 2490
imp 2491 92
+ 2238 733
= 20 2493
imp 2494 92
all 2495
imp 2496 92
imp 2497 92
imp 2492 2498
imp 2499 92
imp 2500 92
imp 2230 2501
imp 2502 92
imp 2503 92
imp 823 2504
imp 2505 92
imp 2506 92
all 2507
imp 2508 92
imp 2509 92
all 2510
imp 2511 92
= 448 1830
imp 2513 92
all 2514
imp 2515 92
+ 1835 151
= 20 2517
imp 2518 92
all 2519
imp 2520 92
imp 2521 92
imp 2516 2522
imp 2523 92
imp 2524 92
imp 1827 2525
imp 2526 92
imp 2527 92
imp 823 2528
imp 2529 92
imp 2530 92
all 2531
imp 2532 92
imp 2533 92
all 2534
imp 2535 92
imp 2536 2264
imp 2537 92
imp 2538 92
imp 2512 2539
imp 2540 92
imp 2541 92
imp 2488 2542
imp 2543 92
imp 2544 92
all 2545
imp 2546 92
imp 2547 92
all 2548
imp 2549 92
imp 2550 92
all 2551
imp 2552 92
imp 2553 92
all 2554
imp 2555 92
imp 2486 2556
imp 2557 92
imp 2482 2558
imp 2559 92
imp 452 215
imp 2536 2338
imp 2562 92
imp 2563 92
imp 2512 2564
imp 2565 92
imp 2566 92
imp 2488 2567
imp 2568 92
imp 2569 92
all 2570
imp 2571 92
imp 2572 92
all 2573
imp 2574 92
imp 2575 92
all 2576
imp 2577 92
imp 2578 92
all 2579
imp 2580 92
imp 2486 2581
imp 2582 92
imp 2561 2583
imp 2584 92
imp 2585 128
imp 2560 2586
all 2587
all 2588
all 2589
all 2590
imp 204 2016
= 1596 151
imp 1685 2073
imp 2594 92
imp 2595 92
imp 2043 2596
imp 2597 92
imp 2598 92
imp 2593 2599
imp 2600 92
imp 2601 92
all 2602
imp 2603 92
imp 2604 92
all 2605
imp 2606 92
imp 2607 92
all 2608
imp 2609 92
imp 2610 92
all 2611
imp 2612 92
imp 110 2613
imp 2614 92
imp 2592 2615
imp 2616 92
all 2617
= 448 261
imp 2619 92
all 2620
imp 2621 92
imp 2622 215
= 545 151
imp 2624 92
all 2625
imp 2626 92
+ 1307 136
= 2628 1063
= 193 2196
imp 2630 92
all 2631
imp 2632 92
imp 2633 1618
all 2634
all 2635
s 1828
* 2637 8
s 2638
= 448 2639
imp 2640 92
all 2641
imp 2642 92
* 0 2639
+ 2644 151
= 20 2645
imp 2646 92
all 2647
imp 2648 92
imp 2649 92
imp 2643 2650
imp 2651 92
imp 2652 92
imp 2636 2653
imp 2654 92
imp 2655 92
imp 823 2656
imp 2657 92
imp 2658 92
all 2659
imp 2660 92
imp 2661 92
all 2662
imp 2663 92
imp 2664 2338
imp 2665 92
imp 2666 92
imp 2512 2667
imp 2668 92
imp 2669 92
imp 2629 2670
imp 2671 92
imp 2672 92
all 2673
imp 2674 92
imp 2675 92
all 2676
imp 2677 92
imp 2678 92
all 2679
imp 2680 92
imp 2681 92
all 2682
imp 2683 92
imp 2627 2684
imp 2685 92
imp 2623 2686
imp 2687 92
+ 1318 0
= 2689 261
imp 2690 92
all 2691
imp 2692 92
imp 2693 240
= 545 447
imp 2695 92
all 2696
imp 2697 92
= 2628 1658
= 1622 2309
imp 2700 92
all 2701
imp 2702 92
+ 2314 733
= 20 2704
imp 2705 92
all 2706
imp 2707 92
imp 2708 92
imp 2703 2709
imp 2710 92
imp 2711 92
imp 2306 2712
imp 2713 92
imp 2714 92
imp 823 2715
imp 2716 92
imp 2717 92
all 2718
imp 2719 92
imp 2720 92
all 2721
imp 2722 92
imp 2664 2412
imp 2724 92
imp 2725 92
imp 2723 2726
imp 2727 92
imp 2728 92
imp 2699 2729
imp 2730 92
imp 2731 92
all 2732
imp 2733 92
imp 2734 92
all 2735
imp 2736 92
imp 2737 92
all 2738
imp 2739 92
imp 2740 92
all 2741
imp 2742 92
imp 2698 2743
imp 2744 92
imp 2694 2745
imp 2746 92
imp 2688 2747
imp 2560 2748
all 2749
all 2750
all 2751
all 2752
imp 2476 92
all 2754
imp 2755 92
all 2756
all 2757
= 21 136
= 448 20
imp 2760 92
all 2761
imp 2762 92
imp 2763 215
= 28 151
imp 2765 92
all 2766
imp 2767 92
= 1818 1063
imp 2512 2455
imp 2770 92
imp 2771 92
imp 2769 2772
imp 2773 92
imp 2774 92
all 2775
imp 2776 92
imp 2777 92
all 2778
imp 2779 92
imp 2780 92
all 2781
imp 2782 92
imp 2783 92
all 2784
imp 2785 92
imp 2768 2786
imp 2787 92
imp 2764 2788
imp 2789 92
imp 2585 2790
imp 2759 2791
all 2792
all 2793
all 2794
all 2795
= 448 1694
imp 2797 92
all 2798
imp 2799 92
+ 1699 151
= 20 2801
imp 2802 92
all 2803
imp 2804 92
imp 2805 92
imp 2800 2806
imp 2807 92
imp 2808 92
imp 1692 2809
imp 2810 92
imp 2811 92
imp 823 2812
imp 2813 92
imp 2814 92
all 2815
imp 2816 92
imp 2817 92
all 2818
imp 2819 92
imp 2181 215
imp 2258 2338
imp 2822 92
imp 2823 92
imp 2223 2824
imp 2825 92
imp 2826 92
imp 2188 2827
imp 2828 92
imp 2829 92
all 2830
imp 2831 92
imp 2832 92
all 2833
imp 2834 92
imp 2835 92
all 2836
imp 2837 92
imp 2838 92
all 2839
imp 2840 92
imp 2186 2841
imp 2842 92
imp 2821 2843
imp 2844 92
= 20 62
imp 2846 92
imp 2845 2847
imp 2848 92
imp 2849 92
imp 2820 2850
imp 2851 92
imp 2852 92
all 2853
imp 2854 92
imp 2855 92
all 2856
imp 2857 92
imp 2858 92
all 2859
imp 2860 92
all 2861
all 2862
imp 1886 215
imp 1969 2338
imp 2865 92
imp 2866 92
imp 1932 2867
imp 2868 92
imp 2869 92
imp 1895 2870
imp 2871 92
imp 2872 92
all 2873
imp 2874 92
imp 2875 92
all 2876
imp 2877 92
imp 2878 92
all 2879
imp 2880 92
imp 2881 92
all 2882
imp 2883 92
imp 1893 2884
imp 2885 92
imp 2864 2886
imp 2887 92
= 151 62
imp 2889 92
imp 2888 2890
imp 2891 92
imp 2892 92
imp 1879 2893
imp 2894 92
imp 2895 92
all 2896
imp 2897 92
imp 2898 92
all 2899
imp 2900 92
imp 2845 2846
imp 2820 2902
imp 2901 2903
all 2904
all 2905
all 2906
all 2907
all 2908
+ 1307 0
= 2910 733
imp 2911 92
all 2912
imp 2913 92
imp 2914 215
+ 733 0
= 2916 1056
imp 2917 92
all 2918
imp 2919 92
+ 1208 136
= 2921 1241
= 1622 1944
imp 2923 92
all 2924
imp 2925 92
+ 1949 733
= 20 2927
imp 2928 92
all 2929
imp 2930 92
imp 2931 92
imp 2926 2932
imp 2933 92
imp 2934 92
imp 1940 2935
imp 2936 92
imp 2937 92
imp 823 2938
imp 2939 92
imp 2940 92
all 2941
imp 2942 92
imp 2943 92
all 2944
imp 2945 92
= 448 2198
imp 2947 92
all 2948
imp 2949 92
+ 2203 151
= 20 2951
imp 2952 92
all 2953
imp 2954 92
imp 2955 92
imp 2950 2956
imp 2957 92
imp 2958 92
imp 2195 2959
imp 2960 92
imp 2961 92
imp 823 2962
imp 2963 92
imp 2964 92
all 2965
imp 2966 92
imp 2967 92
all 2968
imp 2969 92
imp 2970 2338
imp 2971 92
imp 2972 92
imp 2946 2973
imp 2974 92
imp 2975 92
imp 2922 2976
imp 2977 92
imp 2978 92
all 2979
imp 2980 92
imp 2981 92
all 2982
imp 2983 92
imp 2984 92
all 2985
imp 2986 92
imp 2987 92
all 2988
imp 2989 92
imp 2920 2990
imp 2991 92
imp 2915 2992
imp 2993 92
imp 2994 2847
imp 2995 92
imp 2996 92
imp 1685 2997
imp 2998 92
imp 2999 92
all 3000
imp 3001 92
imp 3002 92
all 3003
imp 3004 92
imp 3005 132
imp 2560 3006
all 3007
all 3008
all 3009
all 3010
= 448 1
imp 3012 92
all 3013
imp 3014 92
imp 3015 215
= 5 151
imp 3017 92
all 3018
imp 3019 92
= 2018 1063
imp 2067 2338
imp 3022 92
imp 3023 92
imp 2512 3024
imp 3025 92
imp 3026 92
imp 3021 3027
imp 3028 92
imp 3029 92
all 3030
imp 3031 92
imp 3032 92
all 3033
imp 3034 92
imp 3035 92
all 3036
imp 3037 92
imp 3038 92
all 3039
imp 3040 92
imp 3020 3041
imp 3042 92
imp 3016 3043
imp 3044 92
imp 3045 2847
imp 3046 92
imp 3047 92
imp 2067 3048
imp 3049 92
imp 3050 92
all 3051
imp 3052 92
imp 3053 92
all 3054
imp 3055 92
imp 3056 325
all 3057
all 3058
imp 935 225
imp 141 215
imp 3061 92
imp 3060 3062
imp 3063 92
imp 3064 92
all 3065
imp 3066 92
all 3067
all 3068
imp 2693 215
imp 2723 2667
imp 3071 92
imp 3072 92
imp 2699 3073
imp 3074 92
imp 3075 92
all 3076
imp 3077 92
imp 3078 92
all 3079
imp 3080 92
imp 3081 92
all 3082
imp 3083 92
imp 3084 92
all 3085
imp 3086 92
imp 2698 3087
imp 3088 92
imp 3070 3089
imp 3090 92
* 261 8
* 0 192
= 3092 3093
imp 3091 3094
imp 2560 3095
all 3096
all 3097
all 3098
all 3099
imp 2181 630
* 62 1056
= 3102 20
imp 3103 92
imp 1719 3104
imp 3105 92
imp 3106 92
imp 2258 3107
imp 3108 92
imp 3109 92
imp 2223 3110
imp 3111 92
imp 3112 92
imp 2188 3113
imp 3114 92
imp 3115 92
all 3116
imp 3117 92
imp 3118 92
all 3119
imp 3120 92
imp 3121 92
all 3122
imp 3123 92
imp 3124 92
all 3125
imp 3126 92
imp 2186 3127
imp 3128 92
imp 3101 3129
imp 3130 92
imp 2292 502
imp 2334 2264
imp 3133 92
imp 3134 92
imp 2223 3135
imp 3136 92
imp 3137 92
imp 2299 3138
imp 3139 92
imp 3140 92
all 3141
imp 3142 92
imp 3143 92
all 3144
imp 3145 92
imp 3146 92
all 3147
imp 3148 92
imp 3149 92
all 3150
imp 3151 92
imp 2297 3152
imp 3153 92
imp 3132 3154
imp 3155 92
imp 2186 2483
= 2916 151
imp 3158 92
all 3159
imp 3160 92
imp 3161 215
imp 3162 92
imp 3157 3163
imp 3164 92
* 8 261
= 3166 73
imp 3165 3167
imp 3156 3168
imp 3131 3169
all 3170
all 3171
all 3172
all 3173
all 3174
+ 1598 54
= 193 3176
imp 3177 92
all 3178
imp 3179 92
imp 3180 1618
all 3181
all 3182
+ 1208 54
s 3184
* 3185 8
s 3186
= 448 3187
imp 3188 92
all 3189
imp 3190 92
* 0 3187
+ 3192 151
= 20 3193
imp 3194 92
all 3195
imp 3196 92
imp 3197 92
imp 3191 3198
imp 3199 92
imp 3200 92
imp 3183 3201
imp 3202 92
imp 3203 92
imp 823 3204
imp 3205 92
imp 3206 92
all 3207
imp 3208 92
imp 3209 92
all 3210
imp 3211 92
+ 1056 54
= 1882 3213
imp 3214 92
all 3215
imp 3216 92
imp 3217 215
+ 3213 0
= 3219 1063
imp 3220 92
all 3221
imp 3222 92
+ 1241 54
+ 3224 136
= 3225 1598
+ 1933 54
= 193 3227
imp 3228 92
all 3229
imp 3230 92
imp 3231 1618
all 3232
all 3233
+ 1941 54
s 3235
* 3236 8
s 3237
= 448 3238
imp 3239 92
all 3240
imp 3241 92
* 0 3238
+ 3243 151
= 20 3244
imp 3245 92
all 3246
imp 3247 92
imp 3248 92
imp 3242 3249
imp 3250 92
imp 3251 92
imp 3234 3252
imp 3253 92
imp 3254 92
imp 823 3255
imp 3256 92
imp 3257 92
all 3258
imp 3259 92
imp 3260 92
all 3261
imp 3262 92
imp 3263 2338
imp 3264 92
imp 3265 92
imp 1932 3266
imp 3267 92
imp 3268 92
imp 3226 3269
imp 3270 92
imp 3271 92
all 3272
imp 3273 92
imp 3274 92
all 3275
imp 3276 92
imp 3277 92
all 3278
imp 3279 92
imp 3280 92
all 3281
imp 3282 92
imp 3223 3283
imp 3284 92
imp 3218 3285
imp 3286 92
imp 3287 2890
imp 3288 92
imp 3289 92
imp 3212 3290
imp 3291 92
imp 3292 92
all 3293
imp 3294 92
imp 3295 92
all 3296
imp 3297 92
= 159 151
imp 2186 3299
imp 3161 502
imp 3301 92
imp 3300 3302
imp 3303 92
imp 2888 2847
imp 3305 92
imp 3306 92
imp 1879 3307
imp 3308 92
imp 3309 92
all 3310
imp 3311 92
imp 3312 92
all 3313
imp 3314 92
imp 3315 2846
imp 3304 3316
imp 3298 3317
all 3318
all 3319
all 3320
all 3321
all 3322
imp 3064 887
all 3324
all 3325
all 3326
= 193 1658
imp 3328 92
all 3329
imp 3330 92
imp 3331 1444
all 3332
all 3333
* 2363 8
s 3335
= 545 3336
imp 3337 92
all 3338
imp 3339 92
* 0 3336
+ 3341 136
= 20 3342
imp 3343 92
all 3344
imp 3345 92
imp 3346 92
imp 3340 3347
imp 3348 92
imp 3349 92
imp 3334 3350
imp 3351 92
imp 3352 92
imp 823 3353
imp 3354 92
imp 3355 92
all 3356
imp 3357 92
imp 3358 92
all 3359
imp 3360 92
* 8 136
= 0 3362
imp 3361 3363
imp 1510 3364
all 3365
all 3366
all 3367
all 3368
= 136 62
imp 3370 92
imp 2994 3371
imp 3372 92
imp 3373 92
imp 1685 3374
imp 3375 92
imp 3376 92
all 3377
imp 3378 92
imp 3379 92
all 3380
imp 3381 92
imp 1474 132
imp 3382 3383
all 3384
all 3385
all 3386
all 3387
imp 2560 3383
all 3389
all 3390
all 3391
all 3392
* 8 54
s 3394
+ 3395 0
= 3396 833
imp 3397 92
all 3398
imp 3399 92
+ 838 3394
= 151 3401
imp 3402 92
all 3403
imp 3404 92
imp 3405 92
imp 3400 3406
imp 3407 92
imp 303 3408
imp 1055 3409
all 3410
all 3411
s 3092
= 316 3413
imp 3414 92
all 3415
imp 3416 92
* 0 3413
+ 3418 54
= 20 3419
imp 3420 92
all 3421
imp 3422 92
imp 3423 92
imp 3417 3424
imp 3425 92
imp 3426 92
imp 3412 3427
imp 3428 92
imp 3429 92
imp 823 3430
imp 3431 92
imp 3432 92
all 3433
imp 3434 92
imp 3435 92
all 3436
imp 3437 92
all 3438
imp 2368 630
imp 2334 3107
imp 3441 92
imp 3442 92
imp 2405 3443
imp 3444 92
imp 3445 92
imp 2370 3446
imp 3447 92
imp 3448 92
all 3449
imp 3450 92
imp 3451 92
all 3452
imp 3453 92
imp 3454 92
all 3455
imp 3456 92
imp 3457 92
all 3458
imp 3459 92
imp 738 3460
imp 3461 92
imp 3440 3462
imp 3463 92
= 20 11
imp 2362 3465
imp 2288 3466
imp 3464 3467
all 3468
all 3469
all 3470
all 3471
all 3472
imp 1306 511
all 3474
all 3475
imp 511 3476
all 3477
= 2689 136
imp 3479 92
all 3480
imp 3481 92
imp 3482 502
= 137 447
imp 3484 92
all 3485
imp 3486 92
= 2487 1658
imp 2723 2539
imp 3489 92
imp 3490 92
imp 3488 3491
imp 3492 92
imp 3493 92
all 3494
imp 3495 92
imp 3496 92
all 3497
imp 3498 92
imp 3499 92
all 3500
imp 3501 92
imp 3502 92
all 3503
imp 3504 92
imp 3487 3505
imp 3506 92
imp 3483 3507
imp 3508 92
* 8 315
s 3510
+ 3511 0
= 3512 833
imp 3513 92
all 3514
imp 3515 92
+ 838 3510
= 151 3517
imp 3518 92
all 3519
imp 3520 92
imp 3521 92
imp 3516 3522
imp 3523 92
imp 303 3524
imp 1689 3525
all 3526
all 3527
imp 3528 1708
imp 3529 92
imp 3530 92
imp 823 3531
imp 3532 92
imp 3533 92
all 3534
imp 3535 92
imp 3536 92
all 3537
imp 3538 92
imp 3539 132
imp 3509 3540
all 3541
all 3542
all 3543
all 3544
+ 151 54
s 3546
+ 3547 0
= 3548 136
imp 3549 92
all 3550
imp 3551 92
imp 3552 502
= 137 3546
imp 3554 92
all 3555
imp 3556 92
+ 1063 54
= 2487 3558
= 193 3235
imp 3560 92
all 3561
imp 3562 92
imp 3563 1618
all 3564
all 3565
s 3176
* 3567 8
s 3568
= 1622 3569
imp 3570 92
all 3571
imp 3572 92
* 0 3569
+ 3574 733
= 20 3575
imp 3576 92
all 3577
imp 3578 92
imp 3579 92
imp 3573 3580
imp 3581 92
imp 3582 92
imp 3566 3583
imp 3584 92
imp 3585 92
imp 823 3586
imp 3587 92
imp 3588 92
all 3589
imp 3590 92
imp 3591 92
all 3592
imp 3593 92
imp 3594 2539
imp 3595 92
imp 3596 92
imp 3559 3597
imp 3598 92
imp 3599 92
all 3600
imp 3601 92
imp 3602 92
all 3603
imp 3604 92
imp 3605 92
all 3606
imp 3607 92
imp 3608 92
all 3609
imp 3610 92
imp 3557 3611
imp 3612 92
imp 3553 3613
imp 3614 92
imp 3615 3540
all 3616
all 3617
all 3618
all 3619
* 1208 1056
= 193 3621
imp 3622 92
all 3623
imp 3624 92
imp 3625 1532
all 3626
all 3627
* 1056 151
s 3629
* 3630 8
s 3631
= 545 3632
imp 3633 92
all 3634
imp 3635 92
* 0 3632
+ 3637 136
= 20 3638
imp 3639 92
all 3640
imp 3641 92
imp 3642 92
imp 3636 3643
imp 3644 92
imp 3645 92
imp 3628 3646
imp 3647 92
imp 3648 92
imp 823 3649
imp 3650 92
imp 3651 92
all 3652
imp 3653 92
imp 3654 92
all 3655
imp 3656 92
imp 1306 3657
all 3658
all 3659
imp 1306 3660
all 3661
all 3662
all 3663
= 193 54
imp 3665 92
all 3666
imp 3667 92
imp 3668 847
all 3669
all 3670
* 315 8
s 3672
= 545 3673
imp 3674 92
all 3675
imp 3676 92
* 0 3673
+ 3678 136
= 20 3679
imp 3680 92
all 3681
imp 3682 92
imp 3683 92
imp 3677 3684
imp 3685 92
imp 3686 92
imp 3671 3687
imp 3688 92
imp 3689 92
imp 823 3690
imp 3691 92
imp 3692 92
all 3693
imp 3694 92
imp 3695 92
all 3696
imp 3697 92
all 3698
= 193 315
imp 3700 92
all 3701
imp 3702 92
imp 3703 847
all 3704
all 3705
* 136 136
s 3707
+ 3708 0
s 315
* 3710 8
s 3711
= 3709 3712
imp 3713 92
all 3714
imp 3715 92
* 0 3712
+ 3717 3707
= 20 3718
imp 3719 92
all 3720
imp 3721 92
imp 3722 92
imp 3716 3723
imp 3724 92
imp 3725 92
imp 3706 3726
imp 3727 92
imp 3728 92
imp 823 3729
imp 3730 92
imp 3731 92
all 3732
imp 3733 92
imp 3734 92
all 3735
imp 3736 92
all 3737
* 315 136
+ 3739 54
s 3740
+ 3741 0
= 3742 136
imp 3743 92
all 3744
imp 3745 92
imp 3746 502
= 137 3740
imp 3748 92
all 3749
imp 3750 92
* 315 1056
+ 3752 54
= 2487 3753
* 315 1820
+ 3755 54
= 193 3756
imp 3757 92
all 3758
imp 3759 92
imp 3760 1618
all 3761
all 3762
* 315 1241
+ 3764 54
s 3765
* 3766 8
s 3767
= 1622 3768
imp 3769 92
all 3770
imp 3771 92
* 0 3768
+ 3773 733
= 20 3774
imp 3775 92
all 3776
imp 3777 92
imp 3778 92
imp 3772 3779
imp 3780 92
imp 3781 92
imp 3763 3782
imp 3783 92
imp 3784 92
imp 823 3785
imp 3786 92
imp 3787 92
all 3788
imp 3789 92
imp 3790 92
all 3791
imp 3792 92
imp 3793 2539
imp 3794 92
imp 3795 92
imp 3754 3796
imp 3797 92
imp 3798 92
all 3799
imp 3800 92
imp 3801 92
all 3802
imp 3803 92
imp 3804 92
all 3805
imp 3806 92
imp 3807 92
all 3808
imp 3809 92
imp 3751 3810
imp 3811 92
imp 3747 3812
imp 3813 92
s 3710
* 8 3815
s 3816
+ 3817 0
= 3818 833
imp 3819 92
all 3820
imp 3821 92
+ 838 3816
= 151 3823
imp 3824 92
all 3825
imp 3826 92
imp 3827 92
imp 3822 3828
imp 3829 92
imp 303 3830
imp 1428 3831
all 3832
all 3833
imp 3834 1463
imp 3835 92
imp 3836 92
imp 823 3837
imp 3838 92
imp 3839 92
all 3840
imp 3841 92
imp 3842 92
all 3843
imp 3844 92
imp 3845 132
imp 3814 3846
all 3847
all 3848
all 3849
+ 2406 0
= 3851 1598
imp 3852 92
all 3853
imp 3854 92
* 734 1820
s 3856
= 545 3857
imp 3858 92
all 3859
imp 3860 92
* 0 3857
+ 3862 136
= 1941 3863
imp 3864 92
all 3865
imp 3866 92
imp 3867 92
imp 3861 3868
imp 3869 92
s 2406
* 3871 1820
s 3872
= 193 3873
imp 3874 92
all 3875
imp 3876 92
* 0 3873
+ 3878 20
= 1941 3879
imp 3880 92
all 3881
imp 3882 92
imp 3883 92
imp 3877 3884
imp 3885 92
+ 3871 0
= 3887 733
imp 3888 92
all 3889
imp 3890 92
imp 3891 215
= 2916 2406
imp 3893 92
all 3894
imp 3895 92
+ 1208 1063
= 2921 3897
+ 1904 1941
= 193 3899
imp 3900 92
all 3901
imp 3902 92
imp 3903 1618
all 3904
all 3905
+ 1820 1598
s 3907
* 3908 8
s 3909
= 1622 3910
imp 3911 92
all 3912
imp 3913 92
* 0 3910
+ 3915 733
= 20 3916
imp 3917 92
all 3918
imp 3919 92
imp 3920 92
imp 3914 3921
imp 3922 92
imp 3923 92
imp 3906 3924
imp 3925 92
imp 3926 92
imp 823 3927
imp 3928 92
imp 3929 92
all 3930
imp 3931 92
imp 3932 92
all 3933
imp 3934 92
imp 3935 2973
imp 3936 92
imp 3937 92
imp 3898 3938
imp 3939 92
imp 3940 92
all 3941
imp 3942 92
imp 3943 92
all 3944
imp 3945 92
imp 3946 92
all 3947
imp 3948 92
imp 3949 92
all 3950
imp 3951 92
imp 3896 3952
imp 3953 92
imp 3892 3954
imp 3955 92
= 28 172
imp 3957 92
all 3958
imp 3959 92
imp 3956 3960
imp 3886 3961
imp 3870 3962
imp 2186 3963
imp 3855 3964
all 3965
all 3966
all 3967
all 3968
all 3969
* 315 151
+ 3971 54
+ 3972 0
= 3973 733
imp 3974 92
all 3975
imp 3976 92
* 1318 1056
s 3978
= 545 3979
imp 3980 92
all 3981
imp 3982 92
* 0 3979
+ 3984 136
= 1063 3985
imp 3986 92
all 3987
imp 3988 92
imp 3989 92
imp 3983 3990
imp 3991 92
s 3972
* 3993 1056
s 3994
= 193 3995
imp 3996 92
all 3997
imp 3998 92
* 0 3995
+ 4000 20
= 1063 4001
imp 4002 92
all 4003
imp 4004 92
imp 4005 92
imp 3999 4006
imp 4007 92
imp 1689 3831
all 4009
all 4010
imp 4011 1708
imp 4012 92
imp 4013 92
imp 823 4014
imp 4015 92
imp 4016 92
all 4017
imp 4018 92
imp 4019 92
all 4020
imp 4021 92
imp 4022 3960
imp 4008 4023
imp 3992 4024
imp 3977 4025
imp 3970 4026
all 4027
all 4028
all 4029
all 4030
all 4031
all 4032
all 4033
* 54 20
s 4035
= 316 4036
imp 4037 92
all 4038
imp 4039 92
* 0 4036
+ 4041 54
= 136 4042
imp 4043 92
all 4044
imp 4045 92
imp 4046 92
imp 4040 4047
imp 4048 92
* 315 20
s 4050
= 316 4051
imp 4052 92
all 4053
imp 4054 92
* 0 4051
+ 4056 54
= 136 4057
imp 4058 92
all 4059
imp 4060 92
imp 4061 92
imp 4055 4062
imp 4063 92
+ 3710 0
* 3710 20
s 4066
= 4065 4067
imp 4068 92
all 4069
imp 4070 92
* 0 4067
+ 4072 315
= 136 4073
imp 4074 92
all 4075
imp 4076 92
imp 4077 92
imp 4071 4078
imp 4079 92
= 20 54
imp 4081 92
= 136 802
imp 4083 92
all 4084
imp 4085 92
= 193 940
imp 4087 92
all 4088
imp 4089 92
* 0 940
+ 4091 20
= 1056 4092
imp 4093 92
all 4094
imp 4095 92
imp 4096 92
imp 4090 4097
imp 4098 92
* 392 733
s 4100
= 10 4101
imp 4102 92
all 4103
imp 4104 92
* 0 4101
+ 4106 8
= 1056 4107
imp 4108 92
all 4109
imp 4110 92
imp 4111 92
imp 4105 4112
imp 4113 92
imp 4114 425
imp 4099 4115
imp 4086 4116
imp 4082 4117
imp 2627 4118
all 4119
all 4120
all 4121
= 3851 1056
imp 4123 92
all 4124
imp 4125 92
* 734 1063
s 4127
= 545 4128
imp 4129 92
all 4130
imp 4131 92
* 0 4128
+ 4133 136
= 1208 4134
imp 4135 92
all 4136
imp 4137 92
imp 4138 92
imp 4132 4139
imp 4140 92
* 3871 1063
s 4142
= 193 4143
imp 4144 92
all 4145
imp 4146 92
* 0 4143
+ 4148 20
= 1208 4149
imp 4150 92
all 4151
imp 4152 92
imp 4153 92
imp 4147 4154
imp 4155 92
imp 4156 3961
imp 4141 4157
imp 2186 4158
imp 4126 4159
all 4160
all 4161
all 4162
all 4163
all 4164
imp 3845 210
imp 4099 4166
all 4167
all 4168
imp 511 4169
imp 228 4170
all 4171
imp 4165 4172
imp 4122 4173
imp 4080 4174
imp 4064 4175
imp 4049 4176
all 4177
all 4178
all 4179
+ 0 0
= 8 4181
imp 4182 92
all 4183
imp 4184 92
= 716 8
imp 4186 92
all 4187
imp 4188 92
imp 4185 4189
imp 4189 4185
imp 4191 92
imp 4190 4192
imp 4193 92
all 4194
imp 4185 600
imp 600 4185
imp 4197 92
imp 4196 4198
imp 4199 92
imp 431 4200
all 4201
= 316 261
imp 4203 92
all 4204
imp 4205 92
= 62 447
imp 4207 92
all 4208
imp 4209 92
= 0 261
imp 326 4211
imp 4210 4212
all 4213
imp 4214 92
imp 4206 4215
imp 4216 92
* 8 192
= 0 4218
imp 4217 4219
imp 4217 92
imp 4221 425
imp 4222 92
imp 4220 4223
imp 4224 92
imp 4225 425
imp 4086 4226
imp 4082 4227
all 4228
all 4229
all 4230
= 545 1
imp 4232 92
all 4233
imp 4234 92
* 392 151
s 4236
= 10 4237
imp 4238 92
all 4239
imp 4240 92
* 0 4237
+ 4242 8
= 733 4243
imp 4244 92
all 4245
imp 4246 92
imp 4247 92
imp 4241 4248
imp 4249 92
s 2487
= 316 4251
imp 4252 92
all 4253
imp 4254 92
+ 1063 151
s 4256
= 62 4257
imp 4258 92
all 4259
imp 4260 92
= 0 4251
imp 326 4262
imp 4261 4263
all 4264
imp 4265 92
imp 4255 4266
imp 4267 92
+ 733 20
s 4269
* 8 4270
= 0 4271
imp 4268 4272
imp 4268 92
imp 4274 425
imp 4275 92
imp 4273 4276
imp 4277 92
imp 4250 4278
imp 1017 4279
imp 4235 4280
all 4281
all 4282
all 4283
imp 4284 92
imp 823 4285
imp 4286 92
imp 4287 92
imp 823 4288
imp 4289 92
imp 4290 92
all 4291
imp 4292 92
imp 4293 92
all 4294
imp 4295 92
all 4296
= 545 1208
imp 4298 92
all 4299
imp 4300 92
s 1894
= 316 4302
imp 4303 92
all 4304
imp 4305 92
+ 1598 151
s 4307
= 62 4308
imp 4309 92
all 4310
imp 4311 92
= 0 4302
imp 326 4313
imp 4312 4314
all 4315
imp 4316 92
imp 4306 4317
imp 4318 92
+ 1208 20
s 4320
* 8 4321
= 0 4322
imp 4319 4323
imp 4319 92
imp 4325 425
imp 4326 92
imp 4324 4327
imp 4328 92
imp 4250 4329
imp 1017 4330
imp 4301 4331
all 4332
all 4333
all 4334
imp 4335 92
imp 1498 4336
imp 4337 92
imp 4338 92
imp 823 4339
imp 4340 92
imp 4341 92
all 4342
imp 4343 92
imp 4344 92
all 4345
imp 4346 92
s 1596
= 316 4348
imp 4349 92
all 4350
imp 4351 92
= 62 3871
imp 4353 92
all 4354
imp 4355 92
= 0 4348
imp 326 4357
imp 4356 4358
all 4359
imp 4360 92
imp 4352 4361
imp 4362 92
+ 136 20
s 4364
* 8 4365
= 0 4366
imp 4363 4367
imp 4363 92
imp 4369 425
imp 4370 92
imp 4368 4371
imp 4372 92
= 545 1623
imp 4374 92
all 4375
imp 4376 92
imp 4377 4331
all 4378
all 4379
all 4380
imp 4381 92
imp 3349 4382
imp 4383 92
imp 4384 92
imp 823 4385
imp 4386 92
imp 4387 92
all 4388
imp 4389 92
imp 4390 92
all 4391
imp 4392 92
imp 4373 4393
imp 4347 4394
all 4395
all 4396
all 4397
all 4398
= 545 1063
imp 4400 92
all 4401
imp 4402 92
s 2921
= 316 4404
imp 4405 92
all 4406
imp 4407 92
+ 1241 151
s 4409
= 62 4410
imp 4411 92
all 4412
imp 4413 92
= 0 4404
imp 326 4415
imp 4414 4416
all 4417
imp 4418 92
imp 4408 4419
imp 4420 92
+ 1063 20
s 4422
* 8 4423
= 0 4424
imp 4421 4425
imp 4421 92
imp 4427 425
imp 4428 92
imp 4426 4429
imp 4430 92
imp 4250 4431
imp 1017 4432
imp 4403 4433
all 4434
all 4435
all 4436
imp 4437 92
imp 1197 4438
imp 4439 92
imp 4440 92
imp 823 4441
imp 4442 92
imp 4443 92
all 4444
imp 4445 92
imp 4446 92
all 4447
imp 4448 92
imp 4449 92
all 4450
imp 4451 92
all 4452
all 4453
= 670 8
imp 4455 92
all 4456
imp 4457 92
imp 414 4458
imp 875 4459
all 4460
all 4461
all 4462
imp 431 559
imp 4464 92
imp 4465 92
all 4466
imp 4467 92
imp 326 4468
all 4469
imp 240 92
all 4471
imp 4472 92
imp 4473 215
all 4474
imp 424 424
imp 105 4476
all 4477
imp 4478 92
imp 95 4479
imp 4480 92
imp 4481 92
imp 105 4482
imp 4483 92
all 4484
imp 575 424
imp 1041 4486
all 4487
imp 4488 92
imp 424 4489
imp 4490 92
imp 4491 92
imp 575 4492
imp 4493 92
imp 1041 424
imp 575 4495
all 4496
imp 4497 92
imp 575 4498
imp 4499 92
imp 4500 92
imp 424 4501
imp 4502 92
imp 4494 4503
all 4504
all 4505
all 4506
= 670 21
imp 4508 92
all 4509
imp 4510 92
imp 4511 4458
imp 875 4512
all 4513
all 4514
all 4515
imp 4511 875
imp 4458 4517
all 4518
all 4519
all 4520
+ 20 172
+ 1 670
= 4522 4523
imp 4524 92
all 4525
imp 4526 92
imp 4527 92
all 4528
imp 4529 92
imp 4530 414
all 4531
all 4532
* 733 8
+ 151 4534
* 733 0
+ 136 4536
= 4535 4537
imp 4538 92
all 4539
imp 4540 92
imp 4541 92
all 4542
imp 4543 92
+ 136 4534
+ 20 4536
= 4545 4546
imp 4547 92
all 4548
imp 4549 92
imp 4550 92
all 4551
imp 4552 92
= 4535 4546
imp 4554 92
all 4555
imp 4556 92
imp 4557 92
all 4558
imp 4559 92
imp 4553 4560
imp 4544 4561
all 4562
all 4563
all 4564
all 4565
+ 136 768
* 151 0
+ 20 4568
= 4567 4569
imp 4570 92
all 4571
imp 4572 92
imp 4573 92
all 4574
imp 4575 92
+ 20 768
+ 136 4568
= 4577 4578
imp 4579 92
all 4580
imp 4581 92
imp 4582 92
all 4583
imp 4584 92
imp 4576 4585
all 4586
all 4587
all 4588
= 4568 136
imp 4590 92
all 4591
imp 4592 92
imp 4576 4553
imp 4593 4594
all 4595
all 4596
all 4597
all 4598
imp 414 4530
all 4600
all 4601
imp 928 424
imp 1041 4603
all 4604
imp 4605 92
imp 1041 4606
imp 4607 92
imp 4608 92
imp 575 4609
imp 4610 92
imp 575 4603
all 4612
imp 4613 92
imp 1041 4614
imp 4615 92
imp 4616 92
imp 424 4617
imp 4618 92
imp 4611 4619
imp 4544 4620
all 4621
all 4622
all 4623
all 4624
+ 151 670
= 4522 4626
imp 4627 92
all 4628
imp 4629 92
imp 4630 92
all 4631
imp 4632 92
imp 700 4633
all 4634
all 4635
all 4636
= 136 1
= 8 20
imp 4638 4639
= 193 151
imp 4641 92
all 4642
imp 4643 92
+ 4568 20
= 4645 136
imp 4646 92
all 4647
imp 4648 92
imp 4649 92
imp 4644 4650
imp 4651 92
imp 920 4652
imp 4653 92
imp 4640 4654
imp 4655 92
imp 928 4495
all 4657
imp 4658 92
imp 575 4659
imp 4660 92
imp 4661 92
imp 1041 4662
imp 4663 92
imp 4619 4664
imp 4656 4665
all 4666
all 4667
all 4668
all 4669
imp 4494 92
all 4671
imp 4672 92
imp 935 4673
all 4674
all 4675
all 4676
all 4673
all 4678
* 640 0
= 4680 172
imp 4681 92
all 4682
imp 4683 92
imp 414 4684
all 4685
all 4686
all 4687
imp 630 92
imp 4684 414
imp 4689 4690
all 4691
all 4692
all 4693
= 670 733
imp 4695 92
all 4696
imp 4697 92
= 670 151
imp 4699 92
all 4700
imp 4701 92
= 62 1056
imp 4703 92
all 4704
imp 4705 92
imp 928 1041
imp 4706 4707
all 4708
imp 4709 92
imp 4702 4710
imp 4711 92
imp 4712 92
imp 4698 4713
imp 4714 92
* 20 733
= 62 4716
imp 4717 92
all 4718
imp 4719 92
* 20 151
= 62 4721
imp 4722 92
all 4723
imp 4724 92
* 20 136
= 62 4726
imp 4727 92
all 4728
imp 4729 92
imp 4725 4730
imp 4720 4731
imp 4715 4732
all 4733
all 4734
all 4735
all 4736
all 4737
imp 128 414
all 4739
all 4740
imp 424 325
imp 575 4742
all 4743
= 58 20
imp 4745 92
all 4746
imp 4747 92
imp 424 324
imp 575 4749
all 4750
imp 4751 92
imp 100 4752
imp 4753 92
imp 4754 92
imp 4748 4755
imp 4756 92
imp 4744 4757
all 4758
all 4759
imp 575 325
imp 424 4761
all 4762
= 62 640
imp 4764 92
all 4765
imp 4766 92
imp 4767 575
imp 575 4767
imp 4769 92
imp 4768 4770
imp 4771 92
imp 4763 4772
all 4773
all 4774
all 4775
imp 1041 325
imp 424 4777
all 4778
imp 4767 424
imp 424 4767
imp 4781 92
imp 4780 4782
imp 4783 92
imp 4779 4784
all 4785
all 4786
all 4787
= 316 136
imp 4789 92
all 4790
imp 4791 92
imp 326 668
imp 1041 4793
all 4794
imp 4795 92
imp 4792 4796
imp 4797 92
imp 875 92
imp 4799 4458
imp 879 4800
imp 4800 879
imp 4802 92
imp 4801 4803
imp 4804 92
imp 4798 4805
all 4806
all 4807
all 4808
* 359 0
= 4810 20
imp 4811 92
all 4812
imp 4813 92
imp 4814 92
imp 431 4815
all 4816
imp 424 575
imp 431 4818
all 4819
imp 4820 424
imp 4817 4821
imp 511 4822
all 4823
all 4824
imp 424 128
imp 414 4826
all 4827
all 4828
imp 324 325
all 4830
imp 324 92
imp 431 4832
all 4833
imp 4458 141
imp 1780 4835
all 4836
all 4837
imp 431 4838
all 4839
imp 1780 414
imp 456 4841
all 4842
all 4843
imp 1551 1618
all 4845
all 4846
= 545 1561
imp 4848 92
all 4849
imp 4850 92
+ 1566 136
= 20 4852
imp 4853 92
all 4854
imp 4855 92
imp 4856 92
imp 4851 4857
imp 4858 92
imp 4859 92
imp 4847 4860
imp 4861 92
imp 4862 92
imp 823 4863
imp 4864 92
imp 4865 92
all 4866
imp 4867 92
imp 4868 92
all 4869
imp 4870 92
imp 4871 4458
all 4872
all 4873
imp 1780 4874
all 4875
all 4876
imp 2136 414
imp 2820 4878
all 4879
all 4880
imp 132 4881
all 4882
all 4883
imp 1780 4458
all 4885
imp 132 4886
imp 456 4887
all 4888
all 4889
= 316 733
imp 4891 92
all 4892
imp 4893 92
= 0 733
imp 326 4895
imp 4706 4896
all 4897
imp 4898 92
imp 4894 4899
imp 4900 92
= 2916 20
imp 4902 92
all 4903
imp 4904 92
= 4364 8
imp 4644 215
= 152 20
imp 4908 92
all 4909
imp 4910 92
= 2187 733
imp 1650 2824
imp 4913 92
imp 4914 92
imp 4912 4915
imp 4916 92
imp 4917 92
all 4918
imp 4919 92
imp 4920 92
all 4921
imp 4922 92
imp 4923 92
all 4924
imp 4925 92
imp 4926 92
all 4927
imp 4928 92
imp 4911 4929
imp 4930 92
imp 4907 4931
imp 4932 92
= 4536 8
imp 4934 92
all 4935
imp 4936 92
imp 4933 4937
imp 4906 4938
imp 4905 4939
imp 757 4940
imp 2297 4941
imp 4901 4942
all 4943
all 4944
all 4945
all 4946
all 4947
= 137 21
imp 4949 92
all 4950
imp 4951 92
+ 4365 0
= 4953 136
imp 4954 92
all 4955
imp 4956 92
imp 4957 215
= 137 4364
imp 4959 92
all 4960
imp 4961 92
+ 1056 733
= 2487 4963
= 193 3907
imp 4965 92
all 4966
imp 4967 92
imp 4968 1618
all 4969
all 4970
+ 1241 1208
s 4972
* 4973 8
s 4974
= 1622 4975
imp 4976 92
all 4977
imp 4978 92
* 0 4975
+ 4980 733
= 20 4981
imp 4982 92
all 4983
imp 4984 92
imp 4985 92
imp 4979 4986
imp 4987 92
imp 4988 92
imp 4971 4989
imp 4990 92
imp 4991 92
imp 823 4992
imp 4993 92
imp 4994 92
all 4995
imp 4996 92
imp 4997 92
all 4998
imp 4999 92
imp 5000 2564
imp 5001 92
imp 5002 92
imp 4964 5003
imp 5004 92
imp 5005 92
all 5006
imp 5007 92
imp 5008 92
all 5009
imp 5010 92
imp 5011 92
all 5012
imp 5013 92
imp 5014 92
all 5015
imp 5016 92
imp 4962 5017
imp 5018 92
imp 4958 5019
imp 5020 92
= 4568 8
imp 5022 92
all 5023
imp 5024 92
imp 5021 5025
all 5026
imp 4952 5027
imp 615 5028
imp 1258 5029
imp 4798 5030
all 5031
all 5032
all 5033
= 4810 733
imp 5035 92
all 5036
imp 5037 92
imp 5038 92
imp 431 5039
all 5040
= 72 136
+ 1063 1056
= 11 5043
imp 5044 92
all 5045
imp 5046 92
imp 928 5047
imp 5047 928
imp 5049 92
imp 5048 5050
imp 5051 92
imp 431 5052
all 5053
= 11 1063
imp 5055 92
all 5056
imp 5057 92
imp 1041 5058
imp 5058 1041
imp 5060 92
imp 5059 5061
imp 5062 92
imp 431 5063
all 5064
s 4963
+ 5066 0
= 5067 1056
imp 5068 92
all 5069
imp 5070 92
imp 5071 215
= 1889 4963
imp 5073 92
all 5074
imp 5075 92
= 1894 4972
+ 1933 1904
= 193 5078
imp 5079 92
all 5080
imp 5081 92
imp 5082 1618
all 5083
all 5084
+ 1941 1820
s 5086
* 5087 8
s 5088
= 1622 5089
imp 5090 92
all 5091
imp 5092 92
* 0 5089
+ 5094 733
= 20 5095
imp 5096 92
all 5097
imp 5098 92
imp 5099 92
imp 5093 5100
imp 5101 92
imp 5102 92
imp 5085 5103
imp 5104 92
imp 5105 92
imp 823 5106
imp 5107 92
imp 5108 92
all 5109
imp 5110 92
imp 5111 92
all 5112
imp 5113 92
imp 5114 2867
imp 5115 92
imp 5116 92
imp 5077 5117
imp 5118 92
imp 5119 92
all 5120
imp 5121 92
imp 5122 92
all 5123
imp 5124 92
imp 5125 92
all 5126
imp 5127 92
imp 5128 92
all 5129
imp 5130 92
imp 5076 5131
imp 5132 92
imp 5072 5133
imp 5134 92
= 4568 172
imp 5136 92
all 5137
imp 5138 92
imp 5135 5139
imp 5065 5140
imp 5054 5141
imp 5042 5142
imp 5041 5143
imp 920 5144
imp 2920 5145
all 5146
all 5147
all 5148
all 5149
all 5150
all 5151
imp 2476 511
imp 935 5153
all 5154
all 5155
all 5156
= 152 172
imp 5158 92
all 5159
imp 5160 92
imp 635 5161
imp 5135 5162
imp 5065 5163
imp 5054 5164
imp 5042 5165
imp 5041 5166
imp 920 5167
imp 2920 5168
all 5169
all 5170
all 5171
all 5172
all 5173
all 5174
imp 4225 511
imp 456 5176
all 5177
all 5178
all 5179
* 54 136
s 5181
= 316 5182
imp 5183 92
all 5184
imp 5185 92
* 0 5182
+ 5187 54
= 151 5188
imp 5189 92
all 5190
imp 5191 92
imp 5192 92
imp 5186 5193
imp 5194 92
* 261 1056
s 5196
= 193 5197
imp 5198 92
all 5199
imp 5200 92
* 0 5197
+ 5202 20
= 1063 5203
imp 5204 92
all 5205
imp 5206 92
imp 5207 92
imp 5201 5208
imp 5209 92
* 392 1056
s 5211
= 10 5212
imp 5213 92
all 5214
imp 5215 92
* 0 5212
+ 5217 8
= 1063 5218
imp 5219 92
all 5220
imp 5221 92
imp 5222 92
imp 5216 5223
imp 5224 92
imp 5225 4225
imp 5210 5226
imp 757 5227
all 5228
all 5229
all 5230
imp 5231 511
imp 303 5232
imp 5195 5233
all 5234
all 5235
all 5236
all 5237
imp 414 128
imp 4739 92
imp 5239 5240
imp 5241 92
imp 431 5242
imp 586 5243
all 5244
all 5245
= 4810 136
imp 5247 92
all 5248
imp 5249 92
imp 5250 92
imp 431 5251
all 5252
= 4810 640
imp 5254 92
all 5255
imp 5256 92
imp 5257 92
imp 431 5258
all 5259
imp 559 5260
imp 431 5261
imp 5253 5262
all 5263
all 5264
imp 575 924
imp 924 575
imp 5267 92
imp 5266 5268
imp 5269 92
= 316 447
imp 5271 92
all 5272
imp 5273 92
= 62 734
imp 5275 92
all 5276
imp 5277 92
= 0 447
imp 326 5279
imp 5278 5280
all 5281
imp 5282 92
imp 5274 5283
imp 5284 92
* 20 261
= 8 5286
imp 5285 5287
imp 5285 92
imp 5289 4639
imp 5290 92
imp 5288 5291
imp 5292 92
= 11 447
imp 5294 92
all 5295
imp 5296 92
imp 424 5297
imp 5297 424
imp 5299 92
imp 5298 5300
imp 5301 92
imp 5293 5302
imp 5270 5303
imp 431 5304
all 5305
all 5306
all 5307
all 5308
imp 5231 4817
imp 303 5310
imp 5195 5311
all 5312
all 5313
all 5314
all 5315
+ 5043 0
= 5317 1208
imp 5318 92
all 5319
imp 5320 92
* 1658 1241
s 5322
= 1622 5323
imp 5324 92
all 5325
imp 5326 92
* 0 5323
+ 5328 733
= 1598 5329
imp 5330 92
all 5331
imp 5332 92
imp 5333 92
imp 5327 5334
imp 5335 92
s 5043
* 5337 1241
s 5338
= 448 5339
imp 5340 92
all 5341
imp 5342 92
* 0 5339
+ 5344 151
= 1598 5345
imp 5346 92
all 5347
imp 5348 92
imp 5349 92
imp 5343 5350
imp 5351 92
= 545 1820
imp 5353 92
all 5354
imp 5355 92
* 261 1941
s 5357
= 193 5358
imp 5359 92
all 5360
imp 5361 92
* 0 5358
+ 5363 20
= 1904 5364
imp 5365 92
all 5366
imp 5367 92
imp 5368 92
imp 5362 5369
imp 5370 92
* 392 1941
s 5372
= 10 5373
imp 5374 92
all 5375
imp 5376 92
* 0 5373
+ 5378 8
= 1904 5379
imp 5380 92
all 5381
imp 5382 92
imp 5383 92
imp 5377 5384
imp 5385 92
imp 5386 4225
imp 5371 5387
imp 5356 5388
all 5389
all 5390
all 5391
* 1307 20
s 5393
= 10 5394
imp 5395 92
all 5396
imp 5397 92
* 0 5394
+ 5399 8
= 136 5400
imp 5401 92
all 5402
imp 5403 92
imp 5404 92
imp 5398 5405
imp 5406 92
= 545 1241
imp 5408 92
all 5409
imp 5410 92
+ 1598 136
s 5412
= 316 5413
imp 5414 92
all 5415
imp 5416 92
+ 1820 151
s 5418
= 62 5419
imp 5420 92
all 5421
imp 5422 92
= 0 5413
imp 326 5424
imp 5423 5425
all 5426
imp 5427 92
imp 5417 5428
imp 5429 92
+ 1241 20
s 5431
* 8 5432
= 0 5433
imp 5430 5434
imp 5430 92
imp 5436 425
imp 5437 92
imp 5435 5438
imp 5439 92
imp 4114 5440
imp 4099 5441
imp 5411 5442
all 5443
all 5444
all 5445
= 136 4568
imp 5446 5447
imp 5407 5448
imp 4049 5449
imp 5392 5450
imp 5352 5451
imp 5336 5452
imp 5321 5453
all 5454
all 5455
all 5456
all 5457
all 5458
all 5459
all 5460
all 5461
all 5462
all 5463
* 54 151
s 5465
= 316 5466
imp 5467 92
all 5468
imp 5469 92
* 0 5466
+ 5471 54
= 733 5472
imp 5473 92
all 5474
imp 5475 92
imp 5476 92
imp 5470 5477
imp 5478 92
= 545 1056
imp 5480 92
all 5481
imp 5482 92
* 261 1063
s 5484
= 193 5485
imp 5486 92
all 5487
imp 5488 92
* 0 5485
+ 5490 20
= 1208 5491
imp 5492 92
all 5493
imp 5494 92
imp 5495 92
imp 5489 5496
imp 5497 92
* 392 1063
s 5499
= 10 5500
imp 5501 92
all 5502
imp 5503 92
* 0 5500
+ 5505 8
= 1208 5506
imp 5507 92
all 5508
imp 5509 92
imp 5510 92
imp 5504 5511
imp 5512 92
imp 5513 4225
imp 5498 5514
imp 5483 5515
all 5516
all 5517
all 5518
imp 424 887
imp 888 92
imp 5520 5521
imp 5522 92
imp 5519 5523
imp 1017 5524
imp 5479 5525
imp 431 5526
all 5527
all 5528
all 5529
all 5530
all 5531
= 28 192
imp 5533 92
all 5534
imp 5535 92
= 137 261
imp 5537 92
all 5538
imp 5539 92
= 545 8
imp 5541 92
all 5542
imp 5543 92
imp 5544 145
imp 5540 5545
imp 132 1154
imp 4911 5547
all 5548
hyp
spec 149 8 5550
spec 5549 9 5551
spec 5546 0 5552
spec 126 8 5550
mp 5536 5553 5554
s 3971
= 316 5556
imp 5557 92
all 5558
imp 5559 92
* 0 5556
+ 5561 54
= 733 5562
imp 5563 92
all 5564
imp 5565 92
imp 5566 92
imp 5560 5567
imp 5568 92
* 3710 151
s 5570
= 4065 5571
imp 5572 92
all 5573
imp 5574 92
* 0 5571
+ 5576 315
= 733 5577
imp 5578 92
all 5579
imp 5580 92
imp 5581 92
imp 5575 5582
imp 5583 92
* 447 733
s 5585
= 545 5586
imp 5587 92
all 5588
imp 5589 92
* 0 5586
+ 5591 136
= 1056 5592
imp 5593 92
all 5594
imp 5595 92
imp 5596 92
imp 5590 5597
imp 5598 92
imp 4022 5544
imp 5599 5600
* 734 1056
s 5602
= 193 5603
imp 5604 92
all 5605
imp 5606 92
* 0 5603
+ 5608 20
= 1063 5609
imp 5610 92
all 5611
imp 5612 92
imp 5613 92
imp 5607 5614
imp 5615 92
imp 1654 3831
all 5617
all 5618
= 545 1660
imp 5620 92
all 5621
imp 5622 92
+ 1665 136
= 20 5624
imp 5625 92
all 5626
imp 5627 92
imp 5628 92
imp 5623 5629
imp 5630 92
imp 5631 92
imp 5619 5632
imp 5633 92
imp 5634 92
imp 823 5635
imp 5636 92
imp 5637 92
all 5638
imp 5639 92
imp 5640 92
all 5641
imp 5642 92
imp 5643 210
imp 5616 5644
all 5645
= 137 136
imp 5647 92
all 5648
imp 5649 92
imp 5498 4166
all 5651
all 5652
imp 511 5653
imp 924 5654
= 3851 1208
imp 5656 92
all 5657
imp 5658 92
* 734 1241
s 5660
= 545 5661
imp 5662 92
all 5663
imp 5664 92
* 0 5661
+ 5666 136
= 1598 5667
imp 5668 92
all 5669
imp 5670 92
imp 5671 92
imp 5665 5672
imp 5673 92
* 3871 1241
s 5675
= 193 5676
imp 5677 92
all 5678
imp 5679 92
* 0 5676
+ 5681 20
= 1598 5682
imp 5683 92
all 5684
imp 5685 92
imp 5686 92
imp 5680 5687
imp 5688 92
imp 5689 3961
imp 5674 5690
imp 2186 5691
imp 5659 5692
all 5693
all 5694
all 5695
all 5696
all 5697
imp 5513 425
imp 5498 5699
imp 4086 5700
imp 4082 5701
imp 5483 5702
all 5703
all 5704
all 5705
* 54 733
s 5707
= 316 5708
imp 5709 92
all 5710
imp 5711 92
* 0 5708
+ 5713 54
= 1056 5714
imp 5715 92
all 5716
imp 5717 92
imp 5718 92
imp 5712 5719
imp 5720 92
* 315 733
s 5722
= 316 5723
imp 5724 92
all 5725
imp 5726 92
* 0 5723
+ 5728 54
= 1056 5729
imp 5730 92
all 5731
imp 5732 92
imp 5733 92
imp 5727 5734
imp 5735 92
* 3710 733
s 5737
= 4065 5738
imp 5739 92
all 5740
imp 5741 92
* 0 5738
+ 5743 315
= 1056 5744
imp 5745 92
all 5746
imp 5747 92
imp 5748 92
imp 5742 5749
imp 5750 92
* 261 1208
s 5752
= 193 5753
imp 5754 92
all 5755
imp 5756 92
* 0 5753
+ 5758 20
= 1241 5759
imp 5760 92
all 5761
imp 5762 92
imp 5763 92
imp 5757 5764
imp 5765 92
* 392 1208
s 5767
= 10 5768
imp 5769 92
all 5770
imp 5771 92
* 0 5768
+ 5773 8
= 1241 5774
imp 5775 92
all 5776
imp 5777 92
imp 5778 92
imp 5772 5779
imp 5780 92
imp 5781 425
imp 5766 5782
imp 4086 5783
imp 4082 5784
imp 2627 5785
all 5786
all 5787
all 5788
* 734 1598
s 5790
= 545 5791
imp 5792 92
all 5793
imp 5794 92
* 0 5791
+ 5796 136
= 1820 5797
imp 5798 92
all 5799
imp 5800 92
imp 5801 92
imp 5795 5802
imp 5803 92
* 3871 1598
s 5805
= 193 5806
imp 5807 92
all 5808
imp 5809 92
* 0 5806
+ 5811 20
= 1820 5812
imp 5813 92
all 5814
imp 5815 92
imp 5816 92
imp 5810 5817
imp 5818 92
imp 5819 3961
imp 5804 5820
imp 2186 5821
imp 4126 5822
all 5823
all 5824
all 5825
all 5826
all 5827
imp 5766 4166
all 5829
all 5830
imp 511 5831
imp 228 5832
all 5833
imp 5828 5834
imp 5789 5835
imp 5751 5836
imp 5736 5837
imp 5721 5838
= 1063 4042
imp 5840 92
all 5841
imp 5842 92
imp 5843 92
imp 4040 5844
imp 5845 92
= 1063 4057
imp 5847 92
all 5848
imp 5849 92
imp 5850 92
imp 4055 5851
imp 5852 92
= 1063 4073
imp 5854 92
all 5855
imp 5856 92
imp 5857 92
imp 4071 5858
imp 5859 92
= 1598 4092
imp 5861 92
all 5862
imp 5863 92
imp 5864 92
imp 4090 5865
imp 5866 92
= 1598 4107
imp 5868 92
all 5869
imp 5870 92
imp 5871 92
imp 4105 5872
imp 5873 92
imp 5874 425
imp 5867 5875
imp 4086 5876
imp 4082 5877
imp 2627 5878
all 5879
all 5880
all 5881
= 1941 4134
imp 5883 92
all 5884
imp 5885 92
imp 5886 92
imp 4132 5887
imp 5888 92
= 1941 4149
imp 5890 92
all 5891
imp 5892 92
imp 5893 92
imp 4147 5894
imp 5895 92
imp 5896 3961
imp 5889 5897
imp 2186 5898
imp 4126 5899
all 5900
all 5901
all 5902
all 5903
all 5904
imp 5867 4166
all 5906
all 5907
imp 511 5908
imp 228 5909
all 5910
imp 5905 5911
imp 5882 5912
imp 5860 5913
imp 5853 5914
imp 5846 5915
all 5916
spec 4179 151 5550
spec 5917 136 5918
spec 5839 20 5919
mp 5479 5920 5550
mp 5569 5921 5550
mp 5584 5922 5550
= 136 54
imp 5924 92
= 151 802
imp 5926 92
all 5927
imp 5928 92
= 0 5286
imp 5285 5930
imp 5289 580
imp 5932 92
imp 5931 5933
imp 5934 92
imp 5935 580
imp 5929 5936
imp 5925 5937
= 151 54
imp 5939 92
= 733 802
imp 5941 92
all 5942
imp 5943 92
= 316 734
imp 5945 92
all 5946
imp 5947 92
= 62 1307
imp 5949 92
all 5950
imp 5951 92
= 0 734
imp 326 5953
imp 5952 5954
all 5955
imp 5956 92
imp 5948 5957
imp 5958 92
* 8 447
= 0 5960
imp 5959 5961
imp 5959 92
imp 5963 425
imp 5964 92
imp 5962 5965
imp 5966 92
imp 5967 425
imp 5944 5968
imp 5940 5969
all 5970
spec 4230 20 5550
spec 5971 8 5972
spec 5938 0 5973
mp 4082 5974 5550
mp 4086 5975 5550
= 448 1063
imp 5977 92
all 5978
imp 5979 92
* 447 1208
s 5981
= 545 5982
imp 5983 92
all 5984
imp 5985 92
* 0 5982
+ 5987 136
= 1241 5988
imp 5989 92
all 5990
imp 5991 92
imp 5992 92
imp 5986 5993
imp 5994 92
* 1318 1208
s 5996
= 10 5997
imp 5998 92
all 5999
imp 6000 92
* 0 5997
+ 6002 8
= 1241 6003
imp 6004 92
all 6005
imp 6006 92
imp 6007 92
imp 6001 6008
imp 6009 92
imp 6010 5935
imp 5995 6011
imp 5980 6012
= 1622 1208
imp 6014 92
all 6015
imp 6016 92
= 193 5661
imp 6018 92
all 6019
imp 6020 92
+ 5666 20
= 1598 6022
imp 6023 92
all 6024
imp 6025 92
imp 6026 92
imp 6021 6027
imp 6028 92
* 2363 1241
s 6030
= 10 6031
imp 6032 92
all 6033
imp 6034 92
* 0 6031
+ 6036 8
= 1598 6037
imp 6038 92
all 6039
imp 6040 92
imp 6041 92
imp 6035 6042
imp 6043 92
imp 6044 5967
imp 6029 6045
imp 6017 6046
all 6047
* 261 1598
s 6049
= 193 6050
imp 6051 92
all 6052
imp 6053 92
* 0 6050
+ 6055 20
= 1820 6056
imp 6057 92
all 6058
imp 6059 92
imp 6060 92
imp 6054 6061
imp 6062 92
* 392 1598
s 6064
= 10 6065
imp 6066 92
all 6067
imp 6068 92
* 0 6065
+ 6070 8
= 1820 6071
imp 6072 92
all 6073
imp 6074 92
imp 6075 92
imp 6069 6076
imp 6077 92
imp 6078 4225
imp 6063 6079
imp 5411 6080
all 6081
all 6082
spec 6083 20 5550
spec 6048 8 6084
spec 6013 0 6085
mp 5483 6086 5550
mp 5498 6087 5550
mp 5513 6088 5550
mp 4225 5976 6089
intro 6090
intro 6091
intro 6092
intro 6093
intro 6094
gen 6095
gen 6096
gen 6097
mp 5706 5923 6098
= 545 1598
imp 6100 92
all 6101
imp 6102 92
+ 1820 136
s 6104
= 316 6105
imp 6106 92
all 6107
imp 6108 92
+ 1941 151
s 6110
= 62 6111
imp 6112 92
all 6113
imp 6114 92
= 0 6105
imp 326 6116
imp 6115 6117
all 6118
imp 6119 92
imp 6109 6120
imp 6121 92
+ 1598 20
s 6123
* 8 6124
= 0 6125
imp 6122 6126
imp 6122 92
imp 6128 425
imp 6129 92
imp 6127 6130
imp 6131 92
imp 4250 6132
imp 1017 6133
imp 6103 6134
all 6135
all 6136
all 6137
imp 6138 92
imp 5631 6139
imp 6140 92
imp 6141 92
imp 823 6142
imp 6143 92
imp 6144 92
all 6145
imp 6146 92
imp 6147 92
all 6148
imp 6149 92
imp 6150 92
all 6151
+ 1941 136
s 6153
= 316 6154
imp 6155 92
all 6156
imp 6157 92
+ 1904 151
s 6159
= 62 6160
imp 6161 92
all 6162
imp 6163 92
= 0 6154
imp 326 6165
imp 6164 6166
all 6167
imp 6168 92
imp 6158 6169
imp 6170 92
+ 1820 20
s 6172
* 8 6173
= 0 6174
imp 6171 6175
imp 6171 92
imp 6177 425
imp 6178 92
imp 6176 6179
imp 6180 92
imp 4250 6181
imp 1017 6182
imp 4403 6183
all 6184
all 6185
all 6186
imp 6187 92
imp 1197 6188
imp 6189 92
imp 6190 92
imp 823 6191
imp 6192 92
imp 6193 92
all 6194
imp 6195 92
imp 6196 92
all 6197
imp 6198 92
imp 6199 92
all 6200
imp 6201 92
spec 4453 151 5550
spec 6202 136 6203
= 137 170
imp 6205 92
all 6206
imp 6207 92
= 152 1555
imp 6209 92
all 6210
imp 6211 92
= 2916 3629
imp 6213 92
all 6214
imp 6215 92
= 255 1056
imp 6217 92
all 6218
imp 6219 92
s 3897
+ 6221 0
= 6222 1208
imp 6223 92
all 6224
imp 6225 92
imp 6226 4638
+ 1208 0
= 6228 3897
imp 6229 92
all 6230
imp 6231 92
= 6104 3907
v n16
+ 6234 1896
= 193 6235
imp 6236 92
all 6237
imp 6238 92
imp 6239 1618
all 6240
all 6241
s 5078
* 6243 8
s 6244
= 1622 6245
imp 6246 92
all 6247
imp 6248 92
* 0 6245
+ 6250 733
= 20 6251
imp 6252 92
all 6253
imp 6254 92
imp 6255 92
imp 6249 6256
imp 6257 92
imp 6258 92
imp 6242 6259
imp 6260 92
imp 6261 92
imp 823 6262
imp 6263 92
imp 6264 92
all 6265
imp 6266 92
imp 6267 92
all 6268
imp 6269 92
= 193 6234
imp 6271 92
all 6272
imp 6273 92
imp 6274 1618
all 6275
all 6276
s 1933
* 6278 8
s 6279
= 448 6280
imp 6281 92
all 6282
imp 6283 92
* 0 6280
+ 6285 151
= 20 6286
imp 6287 92
all 6288
imp 6289 92
imp 6290 92
imp 6284 6291
imp 6292 92
imp 6293 92
imp 6277 6294
imp 6295 92
imp 6296 92
imp 823 6297
imp 6298 92
imp 6299 92
all 6300
imp 6301 92
imp 6302 92
all 6303
imp 6304 92
* 62 1063
= 6306 20
imp 6307 92
imp 1719 6308
imp 6309 92
imp 6310 92
imp 6305 6311
imp 6312 92
imp 6313 92
imp 6270 6314
imp 6315 92
imp 6316 92
imp 6233 6317
imp 6318 92
imp 6319 92
all 6320
imp 6321 92
imp 6322 92
all 6323
imp 6324 92
imp 6325 92
all 6326
imp 6327 92
imp 6328 92
all 6329
imp 6330 92
imp 6232 6331
imp 6332 92
imp 6227 6333
imp 6334 92
= 62 1063
imp 6336 92
all 6337
imp 6338 92
= 11 1241
imp 6340 92
all 6341
imp 6342 92
imp 6339 6343
imp 6343 6339
imp 6345 92
imp 6344 6346
imp 6347 92
imp 431 6348
all 6349
= 11 4972
imp 6351 92
all 6352
imp 6353 92
imp 4706 6354
imp 6354 4706
imp 6356 92
imp 6355 6357
imp 6358 92
imp 431 6359
all 6360
* 733 20
= 6362 151
= 4810 1056
imp 6364 92
all 6365
imp 6366 92
imp 6367 92
imp 431 6368
all 6369
= 255 733
imp 6371 92
all 6372
imp 6373 92
+ 1063 0
= 6375 1208
imp 6376 92
all 6377
imp 6378 92
= 6228 1241
imp 6380 92
all 6381
imp 6382 92
= 4810 1063
imp 6384 92
all 6385
imp 6386 92
imp 6387 92
imp 431 6388
all 6389
* 1056 136
= 6391 733
+ 1598 1241
= 11 6393
imp 6394 92
all 6395
imp 6396 92
imp 6339 6397
imp 6397 6339
imp 6399 92
imp 6398 6400
imp 6401 92
imp 431 6402
all 6403
= 62 1208
imp 6405 92
all 6406
imp 6407 92
= 11 1598
imp 6409 92
all 6410
imp 6411 92
imp 6408 6412
imp 6412 6408
imp 6414 92
imp 6413 6415
imp 6416 92
imp 431 6417
all 6418
+ 4973 0
= 6420 1241
imp 6421 92
all 6422
imp 6423 92
imp 6424 215
+ 1241 0
= 6426 4972
imp 6427 92
all 6428
imp 6429 92
= 6153 5086
v n17
+ 6432 6234
= 193 6433
imp 6434 92
all 6435
imp 6436 92
imp 6437 1618
all 6438
all 6439
+ 1896 1933
s 6441
* 6442 8
s 6443
= 1622 6444
imp 6445 92
all 6446
imp 6447 92
* 0 6444
+ 6449 733
= 20 6450
imp 6451 92
all 6452
imp 6453 92
imp 6454 92
imp 6448 6455
imp 6456 92
imp 6457 92
imp 6440 6458
imp 6459 92
imp 6460 92
imp 823 6461
imp 6462 92
imp 6463 92
all 6464
imp 6465 92
imp 6466 92
all 6467
imp 6468 92
= 193 6432
imp 6470 92
all 6471
imp 6472 92
imp 6473 1618
all 6474
all 6475
s 1896
* 6477 8
s 6478
= 448 6479
imp 6480 92
all 6481
imp 6482 92
* 0 6479
+ 6484 151
= 20 6485
imp 6486 92
all 6487
imp 6488 92
imp 6489 92
imp 6483 6490
imp 6491 92
imp 6492 92
imp 6476 6493
imp 6494 92
imp 6495 92
imp 823 6496
imp 6497 92
imp 6498 92
all 6499
imp 6500 92
imp 6501 92
all 6502
imp 6503 92
imp 6504 2338
imp 6505 92
imp 6506 92
imp 6469 6507
imp 6508 92
imp 6509 92
imp 6431 6510
imp 6511 92
imp 6512 92
all 6513
imp 6514 92
imp 6515 92
all 6516
imp 6517 92
imp 6518 92
all 6519
imp 6520 92
imp 6521 92
all 6522
imp 6523 92
imp 6430 6524
imp 6525 92
imp 6425 6526
imp 6527 92
= 255 1063
imp 6529 92
all 6530
imp 6531 92
* 1063 8
= 1889 6533
imp 6534 92
all 6535
imp 6536 92
imp 6532 6537
imp 6528 6538
imp 6419 6539
imp 6404 6540
imp 6392 6541
imp 6390 6542
imp 6220 6543
imp 6383 6544
= 6426 1598
imp 6546 92
all 6547
imp 6548 92
= 4810 1208
imp 6550 92
all 6551
imp 6552 92
imp 6553 92
imp 431 6554
all 6555
= 6533 1056
= 11 3907
imp 6558 92
all 6559
imp 6560 92
imp 6408 6561
imp 6561 6408
imp 6563 92
imp 6562 6564
imp 6565 92
imp 431 6566
all 6567
= 62 1241
imp 6569 92
all 6570
imp 6571 92
= 11 1820
imp 6573 92
all 6574
imp 6575 92
imp 6572 6576
imp 6576 6572
imp 6578 92
imp 6577 6579
imp 6580 92
imp 431 6581
all 6582
s 6393
+ 6584 0
= 6585 1598
imp 6586 92
all 6587
imp 6588 92
imp 6589 215
+ 1598 0
= 6591 6393
imp 6592 92
all 6593
imp 6594 92
+ 1904 136
= 6596 3899
v n18
+ 6598 6432
= 193 6599
imp 6600 92
all 6601
imp 6602 92
imp 6603 1618
all 6604
all 6605
s 6235
* 6607 8
s 6608
= 1622 6609
imp 6610 92
all 6611
imp 6612 92
* 0 6609
+ 6614 733
= 20 6615
imp 6616 92
all 6617
imp 6618 92
imp 6619 92
imp 6613 6620
imp 6621 92
imp 6622 92
imp 6606 6623
imp 6624 92
imp 6625 92
imp 823 6626
imp 6627 92
imp 6628 92
all 6629
imp 6630 92
imp 6631 92
all 6632
imp 6633 92
= 193 6598
imp 6635 92
all 6636
imp 6637 92
imp 6638 1618
all 6639
all 6640
s 6234
* 6642 8
s 6643
= 448 6644
imp 6645 92
all 6646
imp 6647 92
* 0 6644
+ 6649 151
= 20 6650
imp 6651 92
all 6652
imp 6653 92
imp 6654 92
imp 6648 6655
imp 6656 92
imp 6657 92
imp 6641 6658
imp 6659 92
imp 6660 92
imp 823 6661
imp 6662 92
imp 6663 92
all 6664
imp 6665 92
imp 6666 92
all 6667
imp 6668 92
imp 6669 2338
imp 6670 92
imp 6671 92
imp 6634 6672
imp 6673 92
imp 6674 92
imp 6597 6675
imp 6676 92
imp 6677 92
all 6678
imp 6679 92
imp 6680 92
all 6681
imp 6682 92
imp 6683 92
all 6684
imp 6685 92
imp 6686 92
all 6687
imp 6688 92
imp 6595 6689
imp 6690 92
imp 6590 6691
imp 6692 92
= 255 1208
imp 6694 92
all 6695
imp 6696 92
* 1208 8
= 6375 6698
imp 6699 92
all 6700
imp 6701 92
imp 6697 6702
imp 6693 6703
imp 6583 6704
imp 6568 6705
imp 6557 6706
imp 6556 6707
imp 6532 6708
imp 6549 6709
all 6710
= 6591 1820
imp 6712 92
all 6713
imp 6714 92
= 4810 1241
imp 6716 92
all 6717
imp 6718 92
imp 6719 92
imp 431 6720
all 6721
= 72 1063
= 11 5086
imp 6724 92
all 6725
imp 6726 92
imp 6572 6727
imp 6727 6572
imp 6729 92
imp 6728 6730
imp 6731 92
imp 431 6732
all 6733
= 11 1941
imp 6735 92
all 6736
imp 6737 92
imp 1041 6738
imp 6738 1041
imp 6740 92
imp 6739 6741
imp 6742 92
imp 431 6743
all 6744
+ 3908 0
= 6746 1820
imp 6747 92
all 6748
imp 6749 92
imp 6750 215
+ 1820 0
= 6752 3907
imp 6753 92
all 6754
imp 6755 92
+ 1933 136
= 6757 5078
v n19
+ 6759 6598
= 193 6760
imp 6761 92
all 6762
imp 6763 92
imp 6764 1618
all 6765
all 6766
s 6433
* 6768 8
s 6769
= 1622 6770
imp 6771 92
all 6772
imp 6773 92
* 0 6770
+ 6775 733
= 20 6776
imp 6777 92
all 6778
imp 6779 92
imp 6780 92
imp 6774 6781
imp 6782 92
imp 6783 92
imp 6767 6784
imp 6785 92
imp 6786 92
imp 823 6787
imp 6788 92
imp 6789 92
all 6790
imp 6791 92
imp 6792 92
all 6793
imp 6794 92
= 193 6759
imp 6796 92
all 6797
imp 6798 92
imp 6799 1618
all 6800
all 6801
s 6432
* 6803 8
s 6804
= 448 6805
imp 6806 92
all 6807
imp 6808 92
* 0 6805
+ 6810 151
= 20 6811
imp 6812 92
all 6813
imp 6814 92
imp 6815 92
imp 6809 6816
imp 6817 92
imp 6818 92
imp 6802 6819
imp 6820 92
imp 6821 92
imp 823 6822
imp 6823 92
imp 6824 92
all 6825
imp 6826 92
imp 6827 92
all 6828
imp 6829 92
imp 6830 2338
imp 6831 92
imp 6832 92
imp 6795 6833
imp 6834 92
imp 6835 92
imp 6758 6836
imp 6837 92
imp 6838 92
all 6839
imp 6840 92
imp 6841 92
all 6842
imp 6843 92
imp 6844 92
all 6845
imp 6846 92
imp 6847 92
all 6848
imp 6849 92
imp 6756 6850
imp 6851 92
imp 6751 6852
imp 6853 92
= 6228 172
imp 6855 92
all 6856
imp 6857 92
imp 635 6858
imp 6854 6859
imp 6745 6860
imp 6734 6861
imp 6723 6862
imp 6722 6863
imp 6697 6864
imp 6715 6865
all 6866
all 6867
= 6752 1941
imp 6869 92
all 6870
imp 6871 92
= 11 3899
imp 6873 92
all 6874
imp 6875 92
imp 928 6876
imp 6876 928
imp 6878 92
imp 6877 6879
imp 6880 92
imp 431 6881
all 6882
= 11 1904
imp 6884 92
all 6885
imp 6886 92
imp 1041 6887
imp 6887 1041
imp 6889 92
imp 6888 6890
imp 6891 92
imp 431 6892
all 6893
+ 5087 0
= 6895 1941
imp 6896 92
all 6897
imp 6898 92
imp 6899 215
+ 1941 0
= 6901 5086
imp 6902 92
all 6903
imp 6904 92
+ 1896 136
= 6906 6441
v n20
+ 6908 6759
= 193 6909
imp 6910 92
all 6911
imp 6912 92
imp 6913 1618
all 6914
all 6915
s 6599
* 6917 8
s 6918
= 1622 6919
imp 6920 92
all 6921
imp 6922 92
* 0 6919
+ 6924 733
= 20 6925
imp 6926 92
all 6927
imp 6928 92
imp 6929 92
imp 6923 6930
imp 6931 92
imp 6932 92
imp 6916 6933
imp 6934 92
imp 6935 92
imp 823 6936
imp 6937 92
imp 6938 92
all 6939
imp 6940 92
imp 6941 92
all 6942
imp 6943 92
= 193 6908
imp 6945 92
all 6946
imp 6947 92
imp 6948 1618
all 6949
all 6950
s 6598
* 6952 8
s 6953
= 448 6954
imp 6955 92
all 6956
imp 6957 92
* 0 6954
+ 6959 151
= 20 6960
imp 6961 92
all 6962
imp 6963 92
imp 6964 92
imp 6958 6965
imp 6966 92
imp 6967 92
imp 6951 6968
imp 6969 92
imp 6970 92
imp 823 6971
imp 6972 92
imp 6973 92
all 6974
imp 6975 92
imp 6976 92
all 6977
imp 6978 92
imp 6979 2338
imp 6980 92
imp 6981 92
imp 6944 6982
imp 6983 92
imp 6984 92
imp 6907 6985
imp 6986 92
imp 6987 92
all 6988
imp 6989 92
imp 6990 92
all 6991
imp 6992 92
imp 6993 92
all 6994
imp 6995 92
imp 6996 92
all 6997
imp 6998 92
imp 6905 6999
imp 7000 92
imp 6900 7001
imp 7002 92
imp 7003 5162
imp 6894 7004
imp 6883 7005
imp 5042 7006
imp 5041 7007
imp 920 7008
imp 6872 7009
all 7010
all 7011
all 7012
= 2916 1904
imp 7014 92
all 7015
imp 7016 92
+ 1933 1056
= 11 7018
imp 7019 92
all 7020
imp 7021 92
imp 928 7022
imp 7022 928
imp 7024 92
imp 7023 7025
imp 7026 92
imp 431 7027
all 7028
= 11 1933
imp 7030 92
all 7031
imp 7032 92
imp 1041 7033
imp 7033 1041
imp 7035 92
imp 7034 7036
imp 7037 92
imp 431 7038
all 7039
+ 1904 733
s 7041
+ 7042 0
= 7043 1904
imp 7044 92
all 7045
imp 7046 92
imp 7047 215
+ 1904 0
= 7049 7041
imp 7050 92
all 7051
imp 7052 92
+ 6234 136
+ 6234 1208
= 7054 7055
v n21
+ 7057 1904
= 193 7058
imp 7059 92
all 7060
imp 7061 92
imp 7062 1618
all 7063
all 7064
+ 6759 1820
s 7066
* 7067 8
s 7068
= 1622 7069
imp 7070 92
all 7071
imp 7072 92
* 0 7069
+ 7074 733
= 20 7075
imp 7076 92
all 7077
imp 7078 92
imp 7079 92
imp 7073 7080
imp 7081 92
imp 7082 92
imp 7065 7083
imp 7084 92
imp 7085 92
imp 823 7086
imp 7087 92
imp 7088 92
all 7089
imp 7090 92
imp 7091 92
all 7092
imp 7093 92
= 193 7057
imp 7095 92
all 7096
imp 7097 92
imp 7098 1618
all 7099
all 7100
s 6759
* 7102 8
s 7103
= 448 7104
imp 7105 92
all 7106
imp 7107 92
* 0 7104
+ 7109 151
= 20 7110
imp 7111 92
all 7112
imp 7113 92
imp 7114 92
imp 7108 7115
imp 7116 92
imp 7117 92
imp 7101 7118
imp 7119 92
imp 7120 92
imp 823 7121
imp 7122 92
imp 7123 92
all 7124
imp 7125 92
imp 7126 92
all 7127
imp 7128 92
imp 7129 2338
imp 7130 92
imp 7131 92
imp 7094 7132
imp 7133 92
imp 7134 92
imp 7056 7135
imp 7136 92
imp 7137 92
all 7138
imp 7139 92
imp 7140 92
all 7141
imp 7142 92
imp 7143 92
all 7144
imp 7145 92
imp 7146 92
all 7147
imp 7148 92
imp 7053 7149
imp 7150 92
imp 7048 7151
imp 7152 92
imp 7153 5162
imp 7040 7154
imp 7029 7155
imp 5042 7156
imp 5041 7157
imp 920 7158
imp 7017 7159
all 7160
all 7161
all 7162
all 7163
spec 5174 1063 5550
spec 7164 1056 7165
spec 7013 151 7166
spec 6868 733 7167
spec 6711 20 7168
spec 6545 136 7169
mp 6379 7170 5550
= 545 3907
imp 7172 92
all 7173
imp 7174 92
* 261 1896
s 7176
= 193 7177
imp 7178 92
all 7179
imp 7180 92
* 0 7177
+ 7182 20
= 6234 7183
imp 7184 92
all 7185
imp 7186 92
imp 7187 92
imp 7181 7188
imp 7189 92
* 392 1896
s 7191
= 10 7192
imp 7193 92
all 7194
imp 7195 92
* 0 7192
+ 7197 8
= 6234 7198
imp 7199 92
all 7200
imp 7201 92
imp 7202 92
imp 7196 7203
imp 7204 92
imp 7205 4225
imp 7190 7206
imp 7175 7207
all 7208
all 7209
all 7210
* 6221 1941
s 7212
= 1622 7213
imp 7214 92
all 7215
imp 7216 92
* 0 7213
+ 7218 733
= 1904 7219
imp 7220 92
all 7221
imp 7222 92
imp 7223 92
imp 7217 7224
imp 7225 92
* 54 1941
s 7227
= 316 7228
imp 7229 92
all 7230
imp 7231 92
* 0 7228
+ 7233 54
= 1904 7234
imp 7235 92
all 7236
imp 7237 92
imp 7238 92
imp 7232 7239
imp 7240 92
* 54 1904
s 7242
= 316 7243
imp 7244 92
all 7245
imp 7246 92
* 0 7243
+ 7248 54
= 1933 7249
imp 7250 92
all 7251
imp 7252 92
imp 7253 92
imp 7247 7254
imp 7255 92
* 4973 1904
s 7257
= 10 7258
imp 7259 92
all 7260
imp 7261 92
* 0 7258
+ 7263 8
= 1933 7264
imp 7265 92
all 7266
imp 7267 92
imp 7268 92
imp 7262 7269
imp 7270 92
= 545 5086
imp 7272 92
all 7273
imp 7274 92
* 261 6234
s 7276
= 193 7277
imp 7278 92
all 7279
imp 7280 92
* 0 7277
+ 7282 20
= 6432 7283
imp 7284 92
all 7285
imp 7286 92
imp 7287 92
imp 7281 7288
imp 7289 92
* 392 6234
s 7291
= 10 7292
imp 7293 92
all 7294
imp 7295 92
* 0 7292
+ 7297 8
= 6432 7298
imp 7299 92
all 7300
imp 7301 92
imp 7302 92
imp 7296 7303
imp 7304 92
imp 7305 4225
imp 7290 7306
imp 7275 7307
all 7308
all 7309
all 7310
imp 7311 511
imp 7271 7312
imp 7256 7313
* 54 1933
s 7315
= 316 7316
imp 7317 92
all 7318
imp 7319 92
* 0 7316
+ 7321 54
= 1896 7322
imp 7323 92
all 7324
imp 7325 92
imp 7326 92
imp 7320 7327
imp 7328 92
* 192 1933
s 7330
= 10 7331
imp 7332 92
all 7333
imp 7334 92
* 0 7331
+ 7336 8
= 1896 7337
imp 7338 92
all 7339
imp 7340 92
imp 7341 92
imp 7335 7342
imp 7343 92
* 261 6432
s 7345
= 193 7346
imp 7347 92
all 7348
imp 7349 92
* 0 7346
+ 7351 20
= 6598 7352
imp 7353 92
all 7354
imp 7355 92
imp 7356 92
imp 7350 7357
imp 7358 92
* 392 6432
s 7360
= 10 7361
imp 7362 92
all 7363
imp 7364 92
* 0 7361
+ 7366 8
= 6598 7367
imp 7368 92
all 7369
imp 7370 92
imp 7371 92
imp 7365 7372
imp 7373 92
imp 7374 4225
imp 7359 7375
imp 757 7376
all 7377
all 7378
all 7379
imp 7380 511
imp 7344 7381
imp 7329 7382
all 7383
= 6234 5188
imp 7385 92
all 7386
imp 7387 92
imp 7388 92
imp 5186 7389
imp 7390 92
= 6234 296
imp 7392 92
all 7393
imp 7394 92
imp 7395 92
imp 285 7396
imp 7397 92
= 6759 5203
imp 7399 92
all 7400
imp 7401 92
imp 7402 92
imp 5201 7403
imp 7404 92
= 6759 5218
imp 7406 92
all 7407
imp 7408 92
imp 7409 92
imp 5216 7410
imp 7411 92
imp 7412 4225
imp 7405 7413
imp 757 7414
all 7415
all 7416
all 7417
imp 7418 511
imp 7398 7419
imp 7391 7420
all 7421
all 7422
spec 5237 1941 5550
spec 7423 1820 7424
spec 7384 5043 7425
spec 7314 151 7426
mp 7241 7427 5550
mp 7226 7428 5550
= 545 1933
imp 7430 92
all 7431
imp 7432 92
= 448 1896
imp 7434 92
all 7435
imp 7436 92
* 447 6234
s 7438
= 545 7439
imp 7440 92
all 7441
imp 7442 92
* 0 7439
+ 7444 136
= 6432 7445
imp 7446 92
all 7447
imp 7448 92
imp 7449 92
imp 7443 7450
imp 7451 92
* 1318 6234
s 7453
= 10 7454
imp 7455 92
all 7456
imp 7457 92
* 0 7454
+ 7459 8
= 6432 7460
imp 7461 92
all 7462
imp 7463 92
imp 7464 92
imp 7458 7465
imp 7466 92
imp 7467 5935
imp 7452 7468
imp 7437 7469
= 1622 6234
imp 7471 92
all 7472
imp 7473 92
* 734 6432
s 7475
= 193 7476
imp 7477 92
all 7478
imp 7479 92
* 0 7476
+ 7481 20
= 6598 7482
imp 7483 92
all 7484
imp 7485 92
imp 7486 92
imp 7480 7487
imp 7488 92
* 2363 6432
s 7490
= 10 7491
imp 7492 92
all 7493
imp 7494 92
* 0 7491
+ 7496 8
= 6598 7497
imp 7498 92
all 7499
imp 7500 92
imp 7501 92
imp 7495 7502
imp 7503 92
imp 7504 5967
imp 7489 7505
imp 7474 7506
all 7507
= 545 6432
imp 7509 92
all 7510
imp 7511 92
* 261 6598
s 7513
= 193 7514
imp 7515 92
all 7516
imp 7517 92
* 0 7514
+ 7519 20
= 6759 7520
imp 7521 92
all 7522
imp 7523 92
imp 7524 92
imp 7518 7525
imp 7526 92
* 392 6598
s 7528
= 10 7529
imp 7530 92
all 7531
imp 7532 92
* 0 7529
+ 7534 8
= 6759 7535
imp 7536 92
all 7537
imp 7538 92
imp 7539 92
imp 7533 7540
imp 7541 92
imp 7542 4225
imp 7527 7543
imp 7512 7544
all 7545
all 7546
spec 7547 20 5550
spec 7508 8 7548
spec 7470 0 7549
+ 3907 0
= 7551 1933
imp 7552 92
all 7553
imp 7554 92
= 448 5086
imp 7556 92
all 7557
imp 7558 92
+ 5086 0
= 7560 8
imp 7561 92
all 7562
imp 7563 92
= 448 8
imp 7565 92
all 7566
imp 7567 92
imp 7564 7568
imp 7559 7569
= 1622 20
imp 7571 92
all 7572
imp 7573 92
= 1622 8
imp 7575 92
all 7576
imp 7577 92
imp 132 7578
imp 7574 7579
all 7580
spec 149 192 5550
spec 7581 6393 7582
spec 7570 1904 7583
mp 7175 7584 5550
mp 7555 7585 5550
mp 7433 7550 7586
mp 7190 7587 5550
mp 7205 7588 5550
intro 7589
intro 7590
intro 7591
gen 7592
gen 7593
gen 7594
mp 7211 7429 7595
mp 6374 7171 7596
imp 7311 4817
imp 7271 7598
imp 7256 7599
imp 7380 4817
imp 7344 7601
imp 7329 7602
all 7603
imp 7418 4817
imp 7398 7605
imp 7391 7606
all 7607
all 7608
spec 5315 1941 5550
spec 7609 1820 7610
spec 7604 5043 7611
spec 7600 151 7612
mp 7241 7613 5550
mp 7226 7614 5550
mp 7211 7615 7595
mp 6370 7597 7616
imp 7433 7207
all 7618
all 7619
all 7620
* 1623 1941
s 7622
= 2910 7623
imp 7624 92
all 7625
imp 7626 92
* 0 7623
+ 7628 1056
= 1904 7629
imp 7630 92
all 7631
imp 7632 92
imp 7633 92
imp 7627 7634
imp 7635 92
+ 3897 0
= 7637 1820
imp 7638 92
all 7639
imp 7640 92
+ 4972 0
= 7642 1941
imp 7643 92
all 7644
imp 7645 92
* 1828 1904
s 7647
= 1882 7648
imp 7649 92
all 7650
imp 7651 92
* 0 7648
+ 7653 1063
= 1933 7654
imp 7655 92
all 7656
imp 7657 92
imp 7658 92
imp 7652 7659
imp 7660 92
= 2910 7258
imp 7662 92
all 7663
imp 7664 92
+ 7263 1056
= 1933 7666
imp 7667 92
all 7668
imp 7669 92
imp 7670 92
imp 7665 7671
imp 7672 92
= 545 1896
imp 7674 92
all 7675
imp 7676 92
imp 7677 7307
all 7678
all 7679
all 7680
* 1623 20
s 7682
= 10 7683
imp 7684 92
all 7685
imp 7686 92
* 0 7683
+ 7688 8
= 136 7689
imp 7690 92
all 7691
imp 7692 92
imp 7693 92
imp 7687 7694
imp 7695 92
imp 4114 6181
imp 4099 7697
imp 5356 7698
all 7699
all 7700
all 7701
* 1056 0
= 733 7703
imp 7702 7704
imp 7696 7705
imp 4049 7706
imp 7681 7707
imp 7673 7708
imp 7661 7709
imp 7646 7710
+ 6393 0
= 7712 1904
imp 7713 92
all 7714
imp 7715 92
+ 1623 0
* 2231 1933
s 7718
= 7717 7719
imp 7720 92
all 7721
imp 7722 92
* 0 7719
+ 7724 1208
= 1896 7725
imp 7726 92
all 7727
imp 7728 92
imp 7729 92
imp 7723 7730
imp 7731 92
* 6584 1933
s 7733
= 1882 7734
imp 7735 92
all 7736
imp 7737 92
* 0 7734
+ 7739 1063
= 1896 7740
imp 7741 92
all 7742
imp 7743 92
imp 7744 92
imp 7738 7745
imp 7746 92
= 545 6234
imp 7748 92
all 7749
imp 7750 92
imp 7751 7376
all 7752
all 7753
all 7754
= 151 4042
imp 7756 92
all 7757
imp 7758 92
imp 7759 92
imp 4040 7760
imp 7761 92
* 1828 20
s 7763
= 10 7764
imp 7765 92
all 7766
imp 7767 92
* 0 7764
+ 7769 8
= 151 7770
imp 7771 92
all 7772
imp 7773 92
imp 7774 92
imp 7768 7775
imp 7776 92
= 545 1941
imp 7778 92
all 7779
imp 7780 92
= 1063 4092
imp 7782 92
all 7783
imp 7784 92
imp 7785 92
imp 4090 7786
imp 7787 92
= 1063 4107
imp 7789 92
all 7790
imp 7791 92
imp 7792 92
imp 4105 7793
imp 7794 92
s 6596
= 316 7796
imp 7797 92
all 7798
imp 7799 92
+ 1933 151
s 7801
= 62 7802
imp 7803 92
all 7804
imp 7805 92
= 0 7796
imp 326 7807
imp 7806 7808
all 7809
imp 7810 92
imp 7800 7811
imp 7812 92
+ 1941 20
s 7814
* 8 7815
= 0 7816
imp 7813 7817
imp 7813 92
imp 7819 425
imp 7820 92
imp 7818 7821
imp 7822 92
imp 7795 7823
imp 7788 7824
imp 7781 7825
all 7826
all 7827
all 7828
* 1063 0
= 1056 7830
imp 7829 7831
imp 7777 7832
imp 7762 7833
imp 7755 7834
imp 7747 7835
imp 7732 7836
imp 7716 7837
all 7838
+ 1828 0
* 2196 1896
s 7841
= 7840 7842
imp 7843 92
all 7844
imp 7845 92
* 0 7842
+ 7847 1241
= 6234 7848
imp 7849 92
all 7850
imp 7851 92
imp 7852 92
imp 7846 7853
imp 7854 92
* 3908 1896
s 7856
= 7717 7857
imp 7858 92
all 7859
imp 7860 92
* 0 7857
+ 7862 1208
= 6234 7863
imp 7864 92
all 7865
imp 7866 92
imp 7867 92
imp 7861 7868
imp 7869 92
all 7547
* 2231 20
s 7872
= 10 7873
imp 7874 92
all 7875
imp 7876 92
* 0 7873
+ 7878 8
= 136 7879
imp 7880 92
all 7881
imp 7882 92
imp 7883 92
imp 7877 7884
imp 7885 92
= 545 1904
imp 7887 92
all 7888
imp 7889 92
s 6757
= 316 7891
imp 7892 92
all 7893
imp 7894 92
+ 1896 151
s 7896
= 62 7897
imp 7898 92
all 7899
imp 7900 92
= 0 7891
imp 326 7902
imp 7901 7903
all 7904
imp 7905 92
imp 7895 7906
imp 7907 92
+ 1904 20
s 7909
* 8 7910
= 0 7911
imp 7908 7912
imp 7908 92
imp 7914 425
imp 7915 92
imp 7913 7916
imp 7917 92
imp 4114 7918
imp 4099 7919
imp 7890 7920
all 7921
all 7922
all 7923
* 1208 0
= 1063 7925
imp 7924 7926
imp 7886 7927
imp 4049 7928
imp 7871 7929
imp 7870 7930
imp 7855 7931
imp 7555 7932
all 7933
all 7934
= 7560 1896
imp 7936 92
all 7937
imp 7938 92
+ 2231 0
* 1942 6234
s 7941
= 7940 7942
imp 7943 92
all 7944
imp 7945 92
* 0 7942
+ 7947 1598
= 6432 7948
imp 7949 92
all 7950
imp 7951 92
imp 7952 92
imp 7946 7953
imp 7954 92
* 5087 6234
s 7956
= 448 7957
imp 7958 92
all 7959
imp 7960 92
* 0 7957
+ 7962 151
= 6432 7963
imp 7964 92
all 7965
imp 7966 92
imp 7967 92
imp 7961 7968
imp 7969 92
= 545 6598
imp 7971 92
all 7972
imp 7973 92
* 261 6759
s 7975
= 193 7976
imp 7977 92
all 7978
imp 7979 92
* 0 7976
+ 7981 20
= 6908 7982
imp 7983 92
all 7984
imp 7985 92
imp 7986 92
imp 7980 7987
imp 7988 92
* 392 6759
s 7990
= 10 7991
imp 7992 92
all 7993
imp 7994 92
* 0 7991
+ 7996 8
= 6908 7997
imp 7998 92
all 7999
imp 8000 92
imp 8001 92
imp 7995 8002
imp 8003 92
imp 8004 4225
imp 7989 8005
imp 7974 8006
all 8007
all 8008
all 8009
* 2196 20
s 8011
= 10 8012
imp 8013 92
all 8014
imp 8015 92
* 0 8012
+ 8017 8
= 136 8018
imp 8019 92
all 8020
imp 8021 92
imp 8022 92
imp 8016 8023
imp 8024 92
s 6906
= 316 8026
imp 8027 92
all 8028
imp 8029 92
+ 6234 151
s 8031
= 62 8032
imp 8033 92
all 8034
imp 8035 92
= 0 8026
imp 326 8037
imp 8036 8038
all 8039
imp 8040 92
imp 8030 8041
imp 8042 92
+ 1933 20
s 8044
* 8 8045
= 0 8046
imp 8043 8047
imp 8043 92
imp 8049 425
imp 8050 92
imp 8048 8051
imp 8052 92
imp 4114 8053
imp 4099 8054
imp 7433 8055
all 8056
all 8057
all 8058
* 1241 0
= 136 8060
imp 8059 8061
imp 8025 8062
imp 4049 8063
imp 8010 8064
imp 7970 8065
imp 7955 8066
imp 7939 8067
all 8068
all 8069
all 8070
+ 3899 0
= 8072 6234
imp 8073 92
all 8074
imp 8075 92
* 1905 6432
s 8077
= 1622 8078
imp 8079 92
all 8080
imp 8081 92
* 0 8078
+ 8083 733
= 6598 8084
imp 8085 92
all 8086
imp 8087 92
imp 8088 92
imp 8082 8089
imp 8090 92
s 3899
* 8092 6432
s 8093
= 448 8094
imp 8095 92
all 8096
imp 8097 92
* 0 8094
+ 8099 151
= 6598 8100
imp 8101 92
all 8102
imp 8103 92
imp 8104 92
imp 8098 8105
imp 8106 92
= 545 6759
imp 8108 92
all 8109
imp 8110 92
* 261 6908
s 8112
= 193 8113
imp 8114 92
all 8115
imp 8116 92
* 0 8113
+ 8118 20
= 7057 8119
imp 8120 92
all 8121
imp 8122 92
imp 8123 92
imp 8117 8124
imp 8125 92
* 392 6908
s 8127
= 10 8128
imp 8129 92
all 8130
imp 8131 92
* 0 8128
+ 8133 8
= 7057 8134
imp 8135 92
all 8136
imp 8137 92
imp 8138 92
imp 8132 8139
imp 8140 92
imp 8141 4225
imp 8126 8142
imp 8111 8143
all 8144
all 8145
all 8146
* 1942 20
s 8148
= 10 8149
imp 8150 92
all 8151
imp 8152 92
* 0 8149
+ 8154 8
= 136 8155
imp 8156 92
all 8157
imp 8158 92
imp 8159 92
imp 8153 8160
imp 8161 92
s 7054
= 316 8163
imp 8164 92
all 8165
imp 8166 92
+ 6432 151
s 8168
= 62 8169
imp 8170 92
all 8171
imp 8172 92
= 0 8163
imp 326 8174
imp 8173 8175
all 8176
imp 8177 92
imp 8167 8178
imp 8179 92
+ 1896 20
s 8181
* 8 8182
= 0 8183
imp 8180 8184
imp 8180 92
imp 8186 425
imp 8187 92
imp 8185 8188
imp 8189 92
imp 4114 8190
imp 4099 8191
imp 7677 8192
all 8193
all 8194
all 8195
imp 8196 5447
imp 8162 8197
imp 4049 8198
imp 8147 8199
imp 8107 8200
imp 8091 8201
imp 8076 8202
all 8203
all 8204
all 8205
all 8206
+ 7018 0
= 8208 6432
imp 8209 92
all 8210
imp 8211 92
* 6278 6598
s 8213
= 1622 8214
imp 8215 92
all 8216
imp 8217 92
* 0 8214
+ 8219 733
= 6759 8220
imp 8221 92
all 8222
imp 8223 92
imp 8224 92
imp 8218 8225
imp 8226 92
s 7018
* 8228 6598
s 8229
= 448 8230
imp 8231 92
all 8232
imp 8233 92
* 0 8230
+ 8235 151
= 6759 8236
imp 8237 92
all 8238
imp 8239 92
imp 8240 92
imp 8234 8241
imp 8242 92
= 545 6908
imp 8244 92
all 8245
imp 8246 92
* 261 7057
s 8248
= 193 8249
imp 8250 92
all 8251
imp 8252 92
v n22
* 0 8249
+ 8255 20
= 8254 8256
imp 8257 92
all 8258
imp 8259 92
imp 8260 92
imp 8253 8261
imp 8262 92
* 392 7057
s 8264
= 10 8265
imp 8266 92
all 8267
imp 8268 92
* 0 8265
+ 8270 8
= 8254 8271
imp 8272 92
all 8273
imp 8274 92
imp 8275 92
imp 8269 8276
imp 8277 92
imp 8278 4225
imp 8263 8279
imp 8247 8280
all 8281
all 8282
all 8283
+ 6432 136
s 8285
= 316 8286
imp 8287 92
all 8288
imp 8289 92
+ 6598 151
s 8291
= 62 8292
imp 8293 92
all 8294
imp 8295 92
= 0 8286
imp 326 8297
imp 8296 8298
all 8299
imp 8300 92
imp 8290 8301
imp 8302 92
+ 6234 20
s 8304
* 8 8305
= 0 8306
imp 8303 8307
imp 8303 92
imp 8309 425
imp 8310 92
imp 8308 8311
imp 8312 92
imp 4114 8313
imp 4099 8314
imp 5411 8315
all 8316
all 8317
all 8318
imp 8319 5447
imp 5407 8320
imp 4049 8321
imp 8284 8322
imp 8243 8323
imp 8227 8324
imp 8212 8325
all 8326
all 8327
all 8328
all 8329
all 8330
= 5317 6598
imp 8332 92
all 8333
imp 8334 92
* 1658 6759
s 8336
= 1622 8337
imp 8338 92
all 8339
imp 8340 92
* 0 8337
+ 8342 733
= 6908 8343
imp 8344 92
all 8345
imp 8346 92
imp 8347 92
imp 8341 8348
imp 8349 92
* 5337 6759
s 8351
= 448 8352
imp 8353 92
all 8354
imp 8355 92
* 0 8352
+ 8357 151
= 6908 8358
imp 8359 92
all 8360
imp 8361 92
imp 8362 92
imp 8356 8363
imp 8364 92
= 545 7057
imp 8366 92
all 8367
imp 8368 92
* 261 8254
s 8370
= 193 8371
imp 8372 92
all 8373
imp 8374 92
v n23
* 0 8371
+ 8377 20
= 8376 8378
imp 8379 92
all 8380
imp 8381 92
imp 8382 92
imp 8375 8383
imp 8384 92
* 392 8254
s 8386
= 10 8387
imp 8388 92
all 8389
imp 8390 92
* 0 8387
+ 8392 8
= 8376 8393
imp 8394 92
all 8395
imp 8396 92
imp 8397 92
imp 8391 8398
imp 8399 92
imp 8400 4225
imp 8385 8401
imp 8369 8402
all 8403
all 8404
all 8405
imp 8406 5450
imp 8365 8407
imp 8350 8408
imp 8335 8409
all 8410
all 8411
all 8412
all 8413
all 8414
all 8415
* 1658 6908
s 8417
= 1622 8418
imp 8419 92
all 8420
imp 8421 92
* 0 8418
+ 8423 733
= 7057 8424
imp 8425 92
all 8426
imp 8427 92
imp 8428 92
imp 8422 8429
imp 8430 92
* 5337 6908
s 8432
= 448 8433
imp 8434 92
all 8435
imp 8436 92
* 0 8433
+ 8438 151
= 7057 8439
imp 8440 92
all 8441
imp 8442 92
imp 8443 92
imp 8437 8444
imp 8445 92
* 261 8376
s 8447
= 193 8448
imp 8449 92
all 8450
imp 8451 92
v n24
* 0 8448
+ 8454 20
= 8453 8455
imp 8456 92
all 8457
imp 8458 92
imp 8459 92
imp 8452 8460
imp 8461 92
* 392 8376
s 8463
= 10 8464
imp 8465 92
all 8466
imp 8467 92
* 0 8464
+ 8469 8
= 8453 8470
imp 8471 92
all 8472
imp 8473 92
imp 8474 92
imp 8468 8475
imp 8476 92
imp 8477 4225
imp 8462 8478
imp 5356 8479
all 8480
all 8481
all 8482
imp 8483 5450
imp 8446 8484
imp 8431 8485
imp 5321 8486
all 8487
all 8488
all 8489
all 8490
all 8491
all 8492
all 8493
= 8254 5329
imp 8495 92
all 8496
imp 8497 92
imp 8498 92
imp 5327 8499
imp 8500 92
= 8254 5345
imp 8502 92
all 8503
imp 8504 92
imp 8505 92
imp 5343 8506
imp 8507 92
v n25
= 8509 5364
imp 8510 92
all 8511
imp 8512 92
imp 8513 92
imp 5362 8514
imp 8515 92
= 8509 5379
imp 8517 92
all 8518
imp 8519 92
imp 8520 92
imp 5377 8521
imp 8522 92
imp 8523 4225
imp 8516 8524
imp 5356 8525
all 8526
all 8527
all 8528
imp 8529 5450
imp 8508 8530
imp 8501 8531
imp 5321 8532
all 8533
all 8534
all 8535
all 8536
all 8537
all 8538
all 8539
all 8540
spec 5463 1941 5550
spec 8541 1820 8542
spec 8494 1598 8543
spec 8416 1063 8544
spec 8331 1056 8545
spec 8207 733 8546
spec 8071 151 8547
spec 7935 8 8548
spec 7839 0 8549
spec 7711 20 8550
mp 7641 8551 5550
mp 7636 8552 5550
mp 7226 8553 5550
mp 7621 8554 5550
mp 823 8555 5550
mp 5631 8556 5550
mp 6138 8557 5550
refl 151
law 8559
subst 4895 151 6362 8558 8560
mp 6363 7617 8561
= 545 3899
imp 8563 92
all 8564
imp 8565 92
imp 8566 7376
all 8567
all 8568
all 8569
imp 8570 6402
imp 7747 8571
imp 7329 8572
imp 431 8573
* 54 1896
s 8575
= 316 8576
imp 8577 92
all 8578
imp 8579 92
* 0 8576
+ 8581 54
= 6234 8582
imp 8583 92
all 8584
imp 8585 92
imp 8586 92
imp 8580 8587
imp 8588 92
= 193 7857
imp 8590 92
all 8591
imp 8592 92
+ 7862 20
= 6234 8594
imp 8595 92
all 8596
imp 8597 92
imp 8598 92
imp 8593 8599
imp 8600 92
= 545 5078
imp 8602 92
all 8603
imp 8604 92
imp 8605 7544
all 8606
all 8607
all 8608
imp 424 6561
imp 6561 424
imp 8611 92
imp 8610 8612
imp 8613 92
imp 8609 8614
imp 8601 8615
imp 8589 8616
imp 431 8617
all 8618
* 54 6234
s 8620
= 316 8621
imp 8622 92
all 8623
imp 8624 92
* 0 8621
+ 8626 54
= 6432 8627
imp 8628 92
all 8629
imp 8630 92
imp 8631 92
imp 8625 8632
imp 8633 92
imp 5483 8006
all 8635
all 8636
all 8637
imp 8638 5523
imp 7290 8639
imp 8634 8640
imp 431 8641
all 8642
all 8643
= 6598 5472
imp 8645 92
all 8646
imp 8647 92
imp 8648 92
imp 5470 8649
imp 8650 92
= 6598 1010
imp 8652 92
all 8653
imp 8654 92
imp 8655 92
imp 1008 8656
imp 8657 92
= 7057 5491
imp 8659 92
all 8660
imp 8661 92
imp 8662 92
imp 5489 8663
imp 8664 92
= 7057 5506
imp 8666 92
all 8667
imp 8668 92
imp 8669 92
imp 5504 8670
imp 8671 92
imp 8672 4225
imp 8665 8673
imp 5483 8674
all 8675
all 8676
all 8677
imp 8678 5523
imp 8658 8679
imp 8651 8680
imp 431 8681
all 8682
all 8683
all 8684
spec 5531 1904 5550
spec 8685 1941 8686
spec 8644 3897 8687
spec 8619 733 8688
spec 8574 0 8689
mp 431 8690 5550
mp 7256 8691 5550
mp 7673 8692 5550
= 448 6234
imp 8694 92
all 8695
imp 8696 92
* 447 6432
s 8698
= 545 8699
imp 8700 92
all 8701
imp 8702 92
* 0 8699
+ 8704 136
= 6598 8705
imp 8706 92
all 8707
imp 8708 92
imp 8709 92
imp 8703 8710
imp 8711 92
* 1318 6432
s 8713
= 10 8714
imp 8715 92
all 8716
imp 8717 92
* 0 8714
+ 8719 8
= 6598 8720
imp 8721 92
all 8722
imp 8723 92
imp 8724 92
imp 8718 8725
imp 8726 92
imp 8727 5935
imp 8712 8728
imp 8697 8729
= 1622 6432
imp 8731 92
all 8732
imp 8733 92
* 734 6598
s 8735
= 193 8736
imp 8737 92
all 8738
imp 8739 92
* 0 8736
+ 8741 20
= 6759 8742
imp 8743 92
all 8744
imp 8745 92
imp 8746 92
imp 8740 8747
imp 8748 92
* 2363 6598
s 8750
= 10 8751
imp 8752 92
all 8753
imp 8754 92
* 0 8751
+ 8756 8
= 6759 8757
imp 8758 92
all 8759
imp 8760 92
imp 8761 92
imp 8755 8762
imp 8763 92
imp 8764 5967
imp 8749 8765
imp 8734 8766
all 8767
spec 8009 20 5550
spec 8768 8 8769
spec 8730 0 8770
= 448 3899
imp 8772 92
all 8773
imp 8774 92
= 8072 8
imp 8776 92
all 8777
imp 8778 92
imp 8779 7568
imp 8775 8780
spec 7581 3907 7582
spec 8781 1933 8782
mp 7275 8783 5550
mp 7939 8784 5550
mp 7677 8771 8785
mp 7290 8786 5550
mp 7305 8787 5550
intro 8788
intro 8789
intro 8790
gen 8791
gen 8792
gen 8793
mp 7311 8693 8794
intro 8795
gen 8796
mp 6361 8562 8797
= 6228 1820
imp 8799 92
all 8800
imp 8801 92
imp 7781 7307
all 8803
all 8804
all 8805
imp 7890 7376
all 8807
all 8808
all 8809
imp 8810 6417
imp 7732 8811
imp 7329 8812
imp 431 8813
= 193 7842
imp 8815 92
all 8816
imp 8817 92
+ 7847 20
= 6234 8819
imp 8820 92
all 8821
imp 8822 92
imp 8823 92
imp 8818 8824
imp 8825 92
imp 7433 7544
all 8827
all 8828
all 8829
imp 424 6576
imp 6576 424
imp 8832 92
imp 8831 8833
imp 8834 92
imp 8830 8835
imp 8826 8836
imp 8589 8837
imp 431 8838
all 8839
spec 8644 1208 8687
spec 8840 1056 8841
spec 8814 0 8842
mp 431 8843 5550
mp 7256 8844 5550
mp 7661 8845 5550
= 6901 1896
imp 8847 92
all 8848
imp 8849 92
= 448 1904
imp 8851 92
all 8852
imp 8853 92
= 7049 8
imp 8855 92
all 8856
imp 8857 92
imp 8858 7568
imp 8854 8859
spec 7581 1820 7582
spec 8860 1933 8861
mp 7781 8862 5550
mp 8850 8863 5550
mp 7677 8771 8864
mp 7290 8865 5550
mp 7305 8866 5550
intro 8867
intro 8868
intro 8869
gen 8870
gen 8871
gen 8872
mp 8806 8846 8873
intro 8874
gen 8875
intro 8876
= 7642 8
imp 8878 92
all 8879
imp 8880 92
= 6426 8
imp 8882 92
all 8883
imp 8884 92
imp 8881 8885
imp 6430 8886
= 6591 20
imp 8888 92
all 8889
imp 8890 92
= 6591 8
imp 8892 92
all 8893
imp 8894 92
imp 132 8895
imp 8891 8896
all 8897
spec 149 1063 5550
spec 8898 5043 8899
spec 8887 1598 8900
= 5043 5043
spec 6230 1056 5550
refl 5043
law 8904
mp 8902 8903 8905
intro 8906
mp 6232 8901 8907
mp 7641 8908 5550
mp 8802 8877 8909
mp 6350 8798 8910
mp 6335 8911 5550
imp 5356 7207
all 8913
all 8914
all 8915
= 10 7648
imp 8917 92
all 8918
imp 8919 92
+ 7653 8
= 1933 8921
imp 8922 92
all 8923
imp 8924 92
imp 8925 92
imp 8920 8926
imp 8927 92
imp 8806 511
imp 8928 8929
imp 7256 8930
spec 7384 1063 7425
spec 8931 733 8932
mp 7241 8933 5550
mp 7636 8934 5550
= 6752 1933
imp 8936 92
all 8937
imp 8938 92
= 448 1941
imp 8940 92
all 8941
imp 8942 92
= 6901 8
imp 8944 92
all 8945
imp 8946 92
imp 8947 7568
imp 8943 8948
spec 7581 1598 7582
spec 8949 1904 8950
mp 5356 8951 5550
mp 8939 8952 5550
mp 7433 7550 8953
mp 7190 8954 5550
mp 7205 8955 5550
intro 8956
intro 8957
intro 8958
gen 8959
gen 8960
gen 8961
mp 8916 8935 8962
intro 8963
mp 8802 8964 8909
mp 6220 8912 8965
intro 8966
mp 6138 5550 5550
intro 8968
intro 8969
mp 6140 5550 8970
intro 8971
dne 8972
mp 6138 8967 8973
intro 8974
mp 5631 5550 5550
intro 8976
intro 8977
mp 6140 5550 8978
intro 8979
dne 8980
mp 5631 8975 8981
intro 8982
mp 6141 5550 5550
intro 8984
intro 8985
mp 6143 5550 8986
intro 8987
dne 8988
mp 6141 8983 8989
intro 8990
mp 823 5550 5550
intro 8992
intro 8993
mp 6143 5550 8994
intro 8995
dne 8996
mp 823 8991 8997
intro 8998
mp 6144 8999 5550
mp 6216 5550 9000
intro 9001
gen 9002
mp 6146 5550 9003
intro 9004
dne 9005
mp 6212 5550 9006
intro 9007
gen 9008
mp 6149 5550 9009
intro 9010
dne 9011
mp 6208 5550 9012
intro 9013
gen 9014
mp 6152 6204 9015
intro 9016
dne 9017
intro 9018
intro 9019
intro 9020
intro 9021
intro 9022
gen 9023
gen 9024
gen 9025
gen 9026
gen 9027
mp 5698 6099 9028
spec 5655 20 9029
spec 110 20 5550
mp 5650 9030 9031
imp 420 511
imp 711 9033
imp 132 511
imp 456 9035
all 9036
spec 149 54 5550
spec 9037 315 9038
spec 9034 20 9039
spec 259 54 5550
mp 711 9040 9041
mp 4792 9042 5550
mp 635 9032 9043
spec 5646 8 9044
spec 5601 0 9045
mp 1017 9046 5550
mp 3845 9047 5550
intro 9048
= 10 5738
imp 9050 92
all 9051
imp 9052 92
+ 5743 8
= 1056 9054
imp 9055 92
all 9056
imp 9057 92
imp 9058 92
imp 9053 9059
imp 9060 92
imp 9061 92
all 9062
imp 1072 92
all 9064
imp 9065 92
= 1208 296
imp 9067 92
all 9068
imp 9069 92
imp 9070 92
imp 285 9071
imp 9072 92
imp 9073 92
all 9074
imp 9075 92
all 9076
spec 313 151 5550
spec 9077 136 9078
spec 9066 315 9079
* 3710 1056
s 9081
= 10 9082
imp 9083 92
all 9084
imp 9085 92
* 0 9082
+ 9087 8
= 1063 9088
imp 9089 92
all 9090
imp 9091 92
imp 9092 92
imp 9086 9093
imp 9094 92
* 54 315
spec 59 315 5550
= 0 9096
imp 606 9098
imp 606 92
imp 9100 325
imp 9101 92
imp 9099 9102
= 316 151
imp 9104 92
all 9105
imp 9106 92
s 3752
= 316 9108
imp 9109 92
all 9110
imp 9111 92
* 0 9108
+ 9113 54
= 1063 9114
imp 9115 92
all 9116
imp 9117 92
imp 9118 92
imp 9112 9119
imp 9120 92
imp 9103 92
imp 9095 9122
imp 9121 9123
imp 4894 9124
= 316 1056
imp 9126 92
all 9127
imp 9128 92
* 315 1063
s 9130
= 193 9131
imp 9132 92
all 9133
imp 9134 92
* 0 9131
+ 9136 20
= 1208 9137
imp 9138 92
all 9139
imp 9140 92
imp 9141 92
imp 9135 9142
imp 9143 92
* 3710 1063
s 9145
= 10 9146
imp 9147 92
all 9148
imp 9149 92
* 0 9146
+ 9151 8
= 1208 9152
imp 9153 92
all 9154
imp 9155 92
imp 9156 92
imp 9150 9157
imp 9158 92
= 0 3510
imp 606 9160
imp 9100 425
imp 9162 92
imp 9161 9163
imp 9164 92
imp 9159 9165
imp 9144 9166
imp 9129 9167
all 9168
imp 5781 4225
imp 5766 9170
imp 4403 9171
all 9172
all 9173
spec 9174 54 5550
spec 9169 54 9175
spec 9125 0 9176
mp 9107 9177 5550
mp 5736 9178 5550
mp 9061 9179 5550
mp 9099 5550 5550
intro 9181
intro 9182
mp 9103 9180 9183
intro 9184
dne 9185
mp 606 9186 5550
subst 128 9096 315 9097 9187
subst 9095 0 315 9188 5550
mp 5751 5550 9189
intro 9190
gen 9191
mp 9063 9080 9192
intro 9193
dne 9194
mp 5584 9049 9195
intro 9196
= 10 5723
imp 9198 92
all 9199
imp 9200 92
+ 5728 8
= 1056 9202
imp 9203 92
all 9204
imp 9205 92
imp 9206 92
imp 9201 9207
imp 9208 92
imp 9209 92
all 9210
spec 9066 54 9079
= 10 9108
imp 9213 92
all 9214
imp 9215 92
+ 9113 8
= 1063 9217
imp 9218 92
all 9219
imp 9220 92
imp 9221 92
imp 9216 9222
imp 9223 92
= 0 340
imp 332 9225
imp 333 325
imp 9227 92
imp 9226 9228
* 54 1056
s 9230
= 316 9231
imp 9232 92
all 9233
imp 9234 92
* 0 9231
+ 9236 54
= 1063 9237
imp 9238 92
all 9239
imp 9240 92
imp 9241 92
imp 9235 9242
imp 9243 92
imp 9229 92
imp 9224 9245
imp 9244 9246
imp 6374 9247
* 54 1063
s 9249
= 193 9250
imp 9251 92
all 9252
imp 9253 92
* 0 9250
+ 9255 20
= 1208 9256
imp 9257 92
all 9258
imp 9259 92
imp 9260 92
imp 9254 9261
imp 9262 92
= 10 9131
imp 9264 92
all 9265
imp 9266 92
+ 9136 8
= 1208 9268
imp 9269 92
all 9270
imp 9271 92
imp 9272 92
imp 9267 9273
imp 9274 92
= 0 3394
imp 332 9276
imp 333 425
imp 9278 92
imp 9277 9279
imp 9280 92
imp 9275 9281
imp 9263 9282
imp 6220 9283
all 9284
spec 9174 1 5550
spec 9285 54 9286
spec 9248 0 9287
spec 9034 136 9039
mp 711 9289 9041
mp 9107 9290 5550
mp 920 9288 9291
mp 5721 9292 5550
mp 9209 9293 5550
mp 9227 5550 5550
intro 9295
intro 9296
mp 9229 9294 9297
intro 9298
dne 9299
mp 333 9300 5550
subst 9224 0 54 9301 5550
mp 5736 5550 9302
intro 9303
gen 9304
mp 9211 9212 9305
intro 9306
dne 9307
mp 5569 9197 9308
mp 210 5555 9309
intro 9310
intro 9311
intro 9312
intro 9313
intro 9314
gen 9315
gen 9316
gen 9317
gen 9318
gen 9319
intro 9320
= 152 151
imp 9322 92
all 9323
imp 9324 92
= 10 5586
imp 9326 92
all 9327
imp 9328 92
+ 5591 8
= 1056 9330
imp 9331 92
all 9332
imp 9333 92
imp 9334 92
imp 9329 9335
imp 9336 92
imp 414 2768
imp 2768 414
imp 9339 92
imp 9338 9340
imp 9341 92
imp 9337 9342
imp 9325 9343
= 28 733
imp 9345 92
all 9346
imp 9347 92
imp 141 4458
imp 9349 92
imp 4835 9350
imp 9351 92
imp 1072 9352
imp 9348 9353
all 9354
* 831 1056
s 9356
= 10 9357
imp 9358 92
all 9359
imp 9360 92
* 0 9357
+ 9362 8
= 1063 9363
imp 9364 92
all 9365
imp 9366 92
imp 9367 92
imp 9361 9368
imp 9369 92
= 137 192
imp 9371 92
all 9372
imp 9373 92
imp 4458 9374
imp 9374 4458
imp 9376 92
imp 9375 9377
imp 9378 92
imp 9370 9379
imp 1055 9380
all 9381
imp 9355 9382
all 9383
= 10 5708
imp 9385 92
all 9386
imp 9387 92
+ 5713 8
= 1056 9389
imp 9390 92
all 9391
imp 9392 92
imp 9393 92
imp 9388 9394
imp 9395 92
= 28 1
imp 9397 92
all 9398
imp 9399 92
imp 414 9400
imp 9400 414
imp 9402 92
imp 9401 9403
imp 9404 92
imp 9396 9405
imp 3020 9406
all 9407
ind 9355
= 73 54
imp 9410 92
all 9411
imp 9412 92
spec 4833 8 5550
mp 586 9414 5550
= 193 9231
imp 9416 92
all 9417
imp 9418 92
+ 9236 20
= 1063 9420
imp 9421 92
all 9422
imp 9423 92
imp 9424 92
imp 9419 9425
imp 9426 92
= 10 9231
imp 9428 92
all 9429
imp 9430 92
+ 9236 8
= 1063 9432
imp 9433 92
all 9434
imp 9435 92
imp 9436 92
imp 9431 9437
imp 9438 92
imp 9439 128
imp 9427 9440
= 10 9250
imp 9442 92
all 9443
imp 9444 92
+ 9255 8
= 1208 9446
imp 9447 92
all 9448
imp 9449 92
imp 9450 92
imp 9445 9451
imp 9452 92
imp 9453 128
imp 9263 9454
all 9455
= 10 5753
imp 9457 92
all 9458
imp 9459 92
+ 5758 8
= 1241 9461
imp 9462 92
all 9463
imp 9464 92
imp 9465 92
imp 9460 9466
imp 9467 92
imp 9468 128
imp 5766 9469
all 9470
all 9471
= 1598 1010
imp 9473 92
all 9474
imp 9475 92
imp 9476 92
imp 1008 9477
imp 9478 92
= 1598 1136
imp 9480 92
all 9481
imp 9482 92
imp 9483 92
imp 1135 9484
imp 9485 92
imp 9486 128
imp 9479 9487
all 9488
all 9489
all 9490
spec 1149 733 5550
spec 9491 151 9492
spec 9472 1 9493
spec 9456 0 9494
spec 9441 54 9495
mp 9396 9496 5550
mp 5721 9497 5550
subst 4458 0 54 9498 5550
mp 9413 9415 9499
intro 9500
dne 9501
intro 9502
mp 9401 5550 9503
spec 205 54 5550
= 28 54
imp 9506 92
all 9507
imp 9508 92
imp 145 420
imp 4792 9510
imp 132 420
imp 441 9512
all 9513
spec 149 315 5550
spec 9514 8 9515
spec 9511 54 9516
mp 441 5550 5550
intro 9518
intro 9519
mp 585 5550 9520
intro 9521
dne 9522
mp 441 9517 9523
= 5 54
imp 9525 92
all 9526
imp 9527 92
= 137 1
imp 9529 92
all 9530
imp 9531 92
imp 115 145
imp 9532 9533
spec 5549 1 5551
spec 9534 54 9535
mp 9400 9536 5550
spec 115 54 5550
mp 9528 9537 9538
mp 9509 9524 9539
mp 320 9505 9540
intro 9541
dne 9542
intro 9543
mp 9402 9504 9544
intro 9545
intro 9546
intro 9547
gen 9548
mp 9408 9409 9549
= 10 5485
imp 9551 92
all 9552
imp 9553 92
+ 5490 8
= 1208 9555
imp 9556 92
all 9557
imp 9558 92
imp 9559 92
imp 9554 9560
imp 9561 92
imp 9562 92
all 9563
imp 1250 92
all 9565
imp 9566 92
= 1598 296
imp 9568 92
all 9569
imp 9570 92
imp 9571 92
imp 285 9572
imp 9573 92
imp 9574 92
all 9575
imp 9576 92
all 9577
spec 313 1056 5550
spec 9578 733 9579
spec 9567 8 9580
= 4568 20
imp 9582 92
all 9583
imp 9584 92
= 152 261
imp 9586 92
all 9587
imp 9588 92
imp 9585 9589
imp 9589 9585
imp 9591 92
imp 9590 9592
imp 9593 92
= 8 3093
imp 4217 9595
imp 4221 128
imp 9597 92
imp 9596 9598
imp 9599 92
imp 5025 156
imp 156 5025
imp 9602 92
imp 9601 9603
imp 9604 92
= 0 151
imp 326 9606
imp 928 9607
all 9608
imp 9609 92
imp 9107 9610
imp 9611 92
imp 424 924
imp 924 424
imp 9614 92
imp 9613 9615
imp 9616 92
= 20 3166
imp 5285 9618
imp 5289 40
imp 9620 92
imp 9619 9621
imp 9622 92
imp 575 5297
imp 5297 575
imp 9625 92
imp 9624 9626
imp 9627 92
imp 9623 9628
imp 9617 9629
imp 431 9630
= 11 733
imp 9632 92
all 9633
imp 9634 92
imp 575 9635
imp 9635 575
imp 9637 92
imp 9636 9638
imp 9639 92
* 20 447
= 8 9641
imp 5959 9642
imp 5963 4639
imp 9644 92
imp 9643 9645
imp 9646 92
= 11 734
imp 9648 92
all 9649
imp 9650 92
imp 424 9651
imp 9651 424
imp 9653 92
imp 9652 9654
imp 9655 92
imp 9647 9656
imp 9640 9657
imp 431 9658
all 9659
= 11 1056
imp 9661 92
all 9662
imp 9663 92
imp 575 9664
imp 9664 575
imp 9666 92
imp 9665 9667
imp 9668 92
= 316 1307
imp 9670 92
all 9671
imp 9672 92
= 62 1658
imp 9674 92
all 9675
imp 9676 92
= 0 1307
imp 326 9678
imp 9677 9679
all 9680
imp 9681 92
imp 9673 9682
imp 9683 92
* 20 734
= 8 9685
imp 9684 9686
imp 9684 92
imp 9688 4639
imp 9689 92
imp 9687 9690
imp 9691 92
= 11 1307
imp 9693 92
all 9694
imp 9695 92
imp 424 9696
imp 9696 424
imp 9698 92
imp 9697 9699
imp 9700 92
imp 9692 9701
imp 9669 9702
imp 431 9703
all 9704
all 9705
spec 5308 20 5550
spec 9706 0 9707
spec 9660 8 9708
spec 9631 136 9709
mp 9612 9710 5550
= 137 1056
imp 9712 92
all 9713
imp 9714 92
= 152 1063
imp 9716 92
all 9717
imp 9718 92
= 10 5982
imp 9720 92
all 9721
imp 9722 92
+ 5987 8
= 1241 9724
imp 9725 92
all 9726
imp 9727 92
imp 9728 92
imp 9723 9729
imp 9730 92
imp 4937 3161
imp 3161 4937
imp 9733 92
imp 9732 9734
imp 9735 92
imp 9731 9736
imp 9719 9737
spec 9738 0 5550
= 152 447
imp 9740 92
all 9741
imp 9742 92
imp 7568 1154
imp 9743 9744
= 2916 8
imp 9746 92
all 9747
imp 9748 92
imp 132 9749
imp 4905 9750
all 9751
spec 149 20 5550
spec 9752 192 9753
spec 9745 733 9754
spec 126 20 5550
mp 5540 9755 9756
mp 5483 9757 5550
mp 9715 9739 9758
mp 9562 9759 5550
mp 9605 9711 9760
= 193 5500
imp 9762 92
all 9763
imp 9764 92
+ 5505 20
= 1208 9766
imp 9767 92
all 9768
imp 9769 92
imp 9770 92
imp 9765 9771
imp 9772 92
= 193 5982
imp 9774 92
all 9775
imp 9776 92
+ 5987 20
= 1241 9778
imp 9779 92
all 9780
imp 9781 92
imp 9782 92
imp 9777 9783
imp 9784 92
= 0 3166
imp 5285 9786
imp 5289 425
imp 9788 92
imp 9787 9789
imp 9790 92
imp 6010 9791
imp 9785 9792
imp 5980 9793
spec 6048 0 6084
spec 9794 8 9795
mp 5483 9796 5550
mp 9562 9797 5550
mp 9773 9798 5550
mp 9600 9761 9799
mp 9594 5550 9800
intro 9801
gen 9802
mp 9564 9581 9803
intro 9804
dne 9805
intro 9806
intro 9807
gen 9808
intro 9809
gen 9810
mp 9384 9550 9811
spec 9355 20 9812
spec 9344 8 9813
mp 5650 9814 9031
mp 1017 9815 5550
intro 9816
intro 9817
intro 9818
intro 9819
gen 9820
gen 9821
gen 9822
gen 9823
gen 9824
mp 5532 9321 9825
intro 9826
= 1889 1056
imp 9828 92
all 9829
imp 9830 92
= 6375 1063
imp 9832 92
all 9833
imp 9834 92
* 6221 1598
s 9836
= 1622 9837
imp 9838 92
all 9839
imp 9840 92
* 0 9837
+ 9842 733
= 1820 9843
imp 9844 92
all 9845
imp 9846 92
imp 9847 92
imp 9841 9848
imp 9849 92
* 1658 136
s 9851
= 10 9852
imp 9853 92
all 9854
imp 9855 92
* 0 9852
+ 9857 8
= 151 9858
imp 9859 92
all 9860
imp 9861 92
imp 9862 92
imp 9856 9863
imp 9864 92
= 151 4536
imp 9865 9866
imp 9850 9867
imp 9835 9868
= 6228 1208
imp 9870 92
all 9871
imp 9872 92
* 4973 1820
s 9874
= 193 9875
imp 9876 92
all 9877
imp 9878 92
* 0 9875
+ 9880 20
= 1941 9881
imp 9882 92
all 9883
imp 9884 92
imp 9885 92
imp 9879 9886
imp 9887 92
* 1623 151
s 9889
= 10 9890
imp 9891 92
all 9892
imp 9893 92
* 0 9890
+ 9895 8
= 733 9896
imp 9897 92
all 9898
imp 9899 92
imp 9900 92
imp 9894 9901
imp 9902 92
= 8 7703
imp 9903 9904
imp 9888 9905
imp 9873 9906
all 9907
= 137 1241
imp 9909 92
all 9910
imp 9911 92
* 5413 1941
s 9913
= 193 9914
imp 9915 92
all 9916
imp 9917 92
* 0 9914
+ 9919 20
= 1904 9920
imp 9921 92
all 9922
imp 9923 92
imp 9924 92
imp 9918 9925
imp 9926 92
= 10 940
imp 9928 92
all 9929
imp 9930 92
+ 4091 8
= 1056 9932
imp 9933 92
all 9934
imp 9935 92
imp 9936 92
imp 9931 9937
imp 9938 92
= 8 7830
imp 9939 9940
imp 9927 9941
imp 9912 9942
all 9943
all 9944
+ 1598 261
s 9946
* 9947 1941
s 9948
= 193 9949
imp 9950 92
all 9951
imp 9952 92
* 0 9949
+ 9954 20
= 1904 9955
imp 9956 92
all 9957
imp 9958 92
imp 9959 92
imp 9953 9960
imp 9961 92
imp 4114 9940
imp 9962 9963
imp 5411 9964
all 9965
all 9966
imp 9945 9967
all 9968
= 5 1208
imp 9970 92
all 9971
imp 9972 92
+ 1241 1
s 9974
* 9975 1820
s 9976
= 193 9977
imp 9978 92
all 9979
imp 9980 92
* 0 9977
+ 9982 20
= 1941 9983
imp 9984 92
all 9985
imp 9986 92
imp 9987 92
imp 9981 9988
imp 9989 92
= 10 5466
imp 9991 92
all 9992
imp 9993 92
+ 5471 8
= 733 9995
imp 9996 92
all 9997
imp 9998 92
imp 9999 92
imp 9994 10000
imp 10001 92
imp 10002 9904
imp 9990 10003
imp 9973 10004
all 10005
all 10006
ind 9945
= 1063 0
* 1056 54
* 1063 54
= 10011 7830
= 193 5708
imp 10013 92
all 10014
imp 10015 92
+ 5713 20
= 1056 10017
imp 10018 92
all 10019
imp 10020 92
imp 10021 92
imp 10016 10022
imp 10023 92
imp 9396 128
imp 10024 10025
all 9441
imp 9562 128
imp 5498 10028
all 10029
all 10030
= 1241 1010
imp 10032 92
all 10033
imp 10034 92
imp 10035 92
imp 1008 10036
imp 10037 92
= 1241 1136
imp 10039 92
all 10040
imp 10041 92
imp 10042 92
imp 1135 10043
imp 10044 92
imp 10045 128
imp 10038 10046
all 10047
all 10048
all 10049
spec 1149 151 5550
spec 10050 136 10051
spec 10031 1 10052
spec 10027 0 10053
spec 10026 54 10054
mp 10002 10055 5550
mp 5479 10056 5550
refl 0
law 10058
subst 425 0 54 10057 10059
refl 10010
law 10061
subst 10012 54 0 10060 10062
= 0 10011
spec 56 1056 5550
subst 10064 10010 1056 10065 10062
subst 10009 10010 7703 10063 10066
= 1882 9977
imp 10068 92
all 10069
imp 10070 92
+ 9982 1063
= 1941 10072
imp 10073 92
all 10074
imp 10075 92
imp 10076 92
imp 10071 10077
imp 10078 92
+ 1598 1
s 10080
* 10081 1941
s 10082
= 545 10083
imp 10084 92
all 10085
imp 10086 92
* 0 10083
+ 10088 136
= 1904 10089
imp 10090 92
all 10091
imp 10092 92
imp 10093 92
imp 10087 10094
imp 10095 92
= 10 10083
imp 10097 92
all 10098
imp 10099 92
+ 10088 8
= 1904 10101
imp 10102 92
all 10103
imp 10104 92
imp 10105 92
imp 10100 10106
imp 10107 92
imp 10108 775
imp 10096 10109
+ 1820 1
s 10111
* 10112 1904
s 10113
= 193 10114
imp 10115 92
all 10116
imp 10117 92
* 0 10114
+ 10119 20
= 1933 10120
imp 10121 92
all 10122
imp 10123 92
imp 10124 92
imp 10118 10125
imp 10126 92
= 10 10114
imp 10128 92
all 10129
imp 10130 92
+ 10119 8
= 1933 10132
imp 10133 92
all 10134
imp 10135 92
imp 10136 92
imp 10131 10137
imp 10138 92
imp 10139 128
imp 10127 10140
all 10141
* 261 1933
s 10143
= 193 10144
imp 10145 92
all 10146
imp 10147 92
* 0 10144
+ 10149 20
= 1896 10150
imp 10151 92
all 10152
imp 10153 92
imp 10154 92
imp 10148 10155
imp 10156 92
= 10 10144
imp 10158 92
all 10159
imp 10160 92
+ 10149 8
= 1896 10162
imp 10163 92
all 10164
imp 10165 92
imp 10166 92
imp 10161 10167
imp 10168 92
imp 10169 128
imp 10157 10170
all 10171
all 10172
+ 1208 1
= 6234 1010
imp 10175 92
all 10176
imp 10177 92
imp 10178 92
imp 1008 10179
imp 10180 92
= 6234 1136
imp 10182 92
all 10183
imp 10184 92
imp 10185 92
imp 1135 10186
imp 10187 92
imp 10188 128
imp 10181 10189
all 10190
all 10191
all 10192
spec 1149 1820 5550
spec 10193 1598 10194
spec 10173 10174 10195
spec 10142 8 10196
spec 10110 1056 10197
mp 9990 10198 5550
* 9 1941
s 10200
= 7717 10201
imp 10202 92
all 10203
imp 10204 92
* 0 10201
+ 10206 1208
= 1904 10207
imp 10208 92
all 10209
imp 10210 92
imp 10211 92
imp 10205 10212
imp 10213 92
= 0 9974
spec 3 1208 5550
refl 10174
law 10217
subst 10215 10174 1208 10216 10218
subst 10214 1208 10174 10219 5550
mp 10079 10199 10220
subst 775 1056 7703 10067 10221
intro 10222
intro 10223
intro 10224
gen 10225
gen 10226
mp 10007 10008 10227
* 5419 1904
s 10229
= 10 10230
imp 10231 92
all 10232
imp 10233 92
* 0 10230
+ 10235 8
= 1933 10236
imp 10237 92
all 10238
imp 10239 92
imp 10240 92
imp 10234 10241
imp 10242 92
imp 10243 92
all 10244
imp 7344 92
all 10246
imp 10247 92
imp 7398 92
all 10249
imp 10250 92
all 10251
spec 313 1941 5550
spec 10252 1820 10253
spec 10248 5431 10254
= 20 6698
= 10 4128
imp 10257 92
all 10258
imp 10259 92
+ 4133 8
= 1208 10261
imp 10262 92
all 10263
imp 10264 92
imp 10265 92
imp 10260 10266
imp 10267 92
imp 10268 92
all 10269
spec 9567 136 9580
* 1241 20
= 136 10272
+ 1941 733
s 10274
s 10275
* 10276 1933
s 10277
= 448 10278
imp 10279 92
all 10280
imp 10281 92
* 0 10278
+ 10283 151
= 1896 10284
imp 10285 92
all 10286
imp 10287 92
imp 10288 92
imp 10282 10289
imp 10290 92
= 316 10275
imp 10292 92
all 10293
imp 10294 92
+ 1904 1056
s 10296
= 62 10297
imp 10298 92
all 10299
imp 10300 92
= 0 10275
imp 326 10302
imp 10301 10303
all 10304
imp 10305 92
imp 10295 10306
imp 10307 92
* 8 5419
= 136 10309
imp 10308 10310
imp 10308 92
imp 10312 774
imp 10313 92
imp 10311 10314
imp 10315 92
* 0 5419
= 20 10317
imp 10308 10318
imp 10312 775
imp 10320 92
imp 10319 10321
imp 10322 92
= 151 0
* 1598 8
* 1598 0
= 10325 10326
mp 10320 5550 5550
intro 10328
intro 10329
mp 10322 5550 10330
intro 10331
dne 10332
mp 10312 10333 5550
refl 20
law 10335
subst 668 20 0 10334 10336
refl 8060
law 10338
subst 10327 0 20 10337 10339
* 10275 1933
s 10341
= 193 10342
imp 10343 92
all 10344
imp 10345 92
* 0 10342
+ 10347 20
= 1896 10348
imp 10349 92
all 10350
imp 10351 92
imp 10352 92
imp 10346 10353
imp 10354 92
= 2916 1820
imp 10356 92
all 10357
imp 10358 92
= 1889 1941
imp 10360 92
all 10361
imp 10362 92
* 10297 1896
s 10364
= 545 10365
imp 10366 92
all 10367
imp 10368 92
* 0 10365
+ 10370 136
= 6234 10371
imp 10372 92
all 10373
imp 10374 92
imp 10375 92
imp 10369 10376
imp 10377 92
* 1307 1208
s 10379
= 10 10380
imp 10381 92
all 10382
imp 10383 92
* 0 10380
+ 10385 8
= 1241 10386
imp 10387 92
all 10388
imp 10389 92
imp 10390 92
imp 10384 10391
imp 10392 92
= 20 10326
imp 10393 10394
imp 10378 10395
imp 10363 10396
= 6375 1904
imp 10398 92
all 10399
imp 10400 92
+ 1933 1063
s 10402
* 10403 6234
s 10404
= 193 10405
imp 10406 92
all 10407
imp 10408 92
* 0 10405
+ 10410 20
= 6432 10411
imp 10412 92
all 10413
imp 10414 92
imp 10415 92
imp 10409 10416
imp 10417 92
= 10 5323
imp 10419 92
all 10420
imp 10421 92
+ 5328 8
= 1598 10423
imp 10424 92
all 10425
imp 10426 92
imp 10427 92
imp 10422 10428
imp 10429 92
* 1820 0
= 8 10431
imp 10430 10432
imp 10418 10433
imp 10401 10434
all 10435
spec 10436 8 5550
spec 10397 0 10437
= 1622 1820
imp 10439 92
all 10440
imp 10441 92
= 2916 734
imp 10443 92
all 10444
imp 10445 92
= 1889 1307
imp 10447 92
all 10448
imp 10449 92
= 2910 8
imp 10451 92
all 10452
imp 10453 92
= 1889 8
imp 10455 92
all 10456
imp 10457 92
imp 10454 10458
imp 10450 10459
= 6375 20
imp 10461 92
all 10462
imp 10463 92
= 6375 8
imp 10465 92
all 10466
imp 10467 92
imp 132 10468
imp 10464 10469
all 10470
spec 149 151 5550
spec 10471 447 10472
spec 10460 1598 10473
spec 126 151 5550
mp 10446 10474 10475
mp 10442 10476 5550
mp 10359 10438 10477
mp 10355 10478 5550
mp 10268 10479 5550
subst 775 8060 10272 10340 10480
mp 10313 5550 5550
intro 10482
intro 10483
mp 10315 5550 10484
intro 10485
dne 10486
mp 10312 10487 5550
subst 10324 8 10272 10481 10488
mp 10273 5550 10489
intro 10490
* 20 10275
= 10492 0
* 8060 5419
* 10325 10275
= 10495 0
* 1241 10317
* 8 10275
* 1598 10498
= 10499 10326
mp 10319 5550 5550
intro 10501
intro 10502
mp 10322 5550 10503
intro 10504
dne 10505
mp 10308 10506 5550
subst 668 20 10317 10507 10336
refl 10497
law 10509
subst 10500 10317 20 10508 10510
* 151 1241
* 0 10512
* 0 1241
* 1241 1820
* 0 10515
+ 10514 10516
+ 10513 10517
= 0 10499
= 10499 0
* 0 151
* 0 1820
+ 10521 10522
+ 0 10523
* 1241 10524
* 8 1941
+ 828 10526
+ 8 10527
* 1598 10528
= 10529 0
+ 10513 10516
+ 10514 10531
* 8 1598
* 733 1598
* 8 10534
+ 10535 0
+ 10533 10536
+ 10533 0
+ 10535 10538
= 10537 10539
* 20 1820
+ 10541 11
+ 10541 0
+ 8 10543
= 10542 10544
all 10545
spec 37 10514 5550
spec 10546 10513 10547
spec 10540 10516 10548
* 1241 10523
+ 8060 10550
* 1598 10527
+ 10325 10552
= 10553 0
+ 10514 10550
+ 10533 10552
= 10556 10538
= 10552 0
* 1241 10521
* 1241 10522
+ 10559 10560
* 1598 828
* 1598 10526
+ 10562 10563
= 10564 0
+ 10513 10560
+ 10535 10563
= 10567 10536
= 10563 0
* 10514 1820
* 10533 0
* 8 10326
= 10571 10572
spec 89 0 5550
spec 88 1241 10574
spec 10573 1820 10575
* 8060 1820
* 10325 1941
* 0 1941
= 10578 10579
* 0 1598
= 10326 10581
spec 69 1241 5550
spec 10582 0 10583
refl 10577
law 10585
subst 10580 8060 10514 10584 10586
= 0 10578
* 10325 0
* 1598 62
= 10589 10590
* 1820 8
* 10592 0
* 1820 62
= 10593 10594
all 10595
spec 89 1241 5550
spec 10596 0 10597
spec 10591 1820 10598
subst 10588 10577 10560 10599 10586
subst 10569 10577 10570 10587 10600
subst 10569 10570 10516 10576 10601
refl 10566
law 10603
subst 10568 10560 10516 10602 10604
+ 0 10563
= 10564 10606
= 10562 0
* 1241 151
* 0 10609
* 1598 733
* 8 10611
= 10612 62
spec 10582 151 10583
refl 10610
law 10615
subst 10613 10609 10512 10614 10616
* 10514 151
spec 10573 151 10575
* 8060 151
* 10325 733
* 0 733
= 10621 10622
refl 10620
law 10624
subst 10623 8060 10514 10584 10625
= 0 10621
spec 10591 151 10598
subst 10627 10620 10559 10628 10625
subst 10608 10620 10618 10626 10629
subst 10608 10618 10610 10619 10630
subst 10608 10610 10513 10617 10631
refl 10561
law 10633
subst 10607 10559 10513 10632 10634
subst 10565 10566 10531 10605 10635
+ 828 0
* 1598 10637
+ 10562 10326
= 10638 10639
* 1820 11
+ 10592 10431
= 10641 10642
all 10643
spec 77 1241 5550
spec 10644 10521 10645
spec 10640 10522 10646
subst 10558 10561 10531 10636 10647
refl 10555
law 10649
subst 10557 10550 10531 10648 10650
+ 0 10552
= 10553 10652
refl 10551
law 10654
subst 10653 8060 10514 10584 10655
subst 10554 10555 10532 10651 10656
* 1598 11
+ 10325 10326
= 10658 10659
spec 10644 0 10645
spec 10660 10523 10661
subst 10530 10551 10532 10657 10662
subst 10530 10532 10518 10549 10663
= 10498 0
+ 151 1820
+ 54 10666
* 0 10667
+ 733 1941
+ 54 10669
* 8 10670
= 10671 0
* 0 10666
+ 55 10673
* 8 10669
+ 3394 10675
= 10676 0
+ 0 10673
+ 8 10675
= 10679 11
* 8 2916
+ 828 62
= 10681 10682
spec 77 0 5550
spec 76 151 10684
spec 10683 1820 10685
refl 10678
law 10687
subst 10680 10673 10523 10686 10688
+ 0 10675
= 10676 10690
spec 56 0 5550
refl 10674
law 10693
subst 10691 55 0 10692 10694
subst 10677 10678 10524 10689 10695
* 8 255
+ 3394 62
= 10697 10698
spec 76 54 10684
spec 10699 10666 10700
subst 10672 10674 10524 10696 10701
= 10498 62
= 10275 0
+ 10666 54
+ 10669 54
= 10706 0
+ 54 1820
+ 151 10708
+ 733 255
+ 54 2916
= 10710 10711
+ 1056 11
+ 8 1889
= 10713 10714
all 10715
spec 37 151 5550
spec 10716 54 10717
spec 10712 1820 10718
+ 1820 54
+ 151 10720
+ 733 3235
= 10722 2916
+ 0 1941
= 6901 10724
spec 18 1820 5550
spec 10725 54 10726
refl 10721
law 10728
subst 10723 10720 10708 10727 10729
+ 10669 0
+ 733 6901
= 10731 10732
+ 1056 8
+ 10734 0
= 10735 10713
all 10736
spec 26 151 5550
spec 10737 1820 10738
spec 10733 54 10739
subst 10707 10721 10709 10730 10740
subst 10707 10709 10667 10719 10741
s 10666
= 0 10706
+ 10666 1
s 10745
+ 10669 1
s 10747
= 10748 217
add0 10666
law 10750
refl 10746
law 10752
subst 10749 10745 10666 10751 10753
addS 10666 1
law 10755
subst 10707 10746 10743 10754 10756
refl 10705
law 10758
subst 10744 10705 10743 10757 10759
= 10275 217
spec 10725 151 10726
refl 5419
law 10763
subst 10761 5418 10666 10762 10764
subst 10704 10743 10705 10760 10765
subst 10704 10705 10667 10742 10766
refl 10317
law 10768
subst 10703 5419 10667 10767 10769
subst 10665 10668 10524 10702 10770
subst 10500 10317 10524 10771 10510
subst 10520 10525 10518 10664 10772
subst 10519 10497 10518 10773 10510
* 10514 10667
* 10533 10670
= 10776 0
* 10514 54
* 10514 10666
+ 10778 10779
* 10533 54
* 10533 10669
+ 10781 10782
= 10783 0
+ 10514 10779
+ 10533 10782
= 10786 10538
= 10782 0
+ 10618 10570
* 10533 733
* 10533 1941
+ 10790 10791
= 10792 0
+ 10513 10570
+ 10535 10791
= 10795 10536
refl 10794
law 10797
subst 10796 10570 10516 10576 10798
+ 0 10791
= 10792 10800
= 10790 0
subst 10802 10610 10513 10617 10619
refl 10789
law 10804
subst 10801 10618 10513 10803 10805
subst 10793 10794 10531 10799 10806
* 10533 2916
+ 10790 10571
= 10808 10809
* 10541 11
* 10541 8
* 10541 0
+ 10812 10813
= 10811 10814
all 10815
spec 77 10514 5550
spec 10816 151 10817
spec 10810 1820 10818
subst 10788 10789 10531 10807 10819
refl 10785
law 10821
subst 10787 10779 10531 10820 10822
+ 0 10782
= 10783 10824
spec 56 10514 5550
refl 10780
law 10827
subst 10825 10778 10514 10826 10828
subst 10784 10785 10532 10823 10829
* 10533 255
+ 10781 10571
= 10831 10832
spec 10816 54 10817
spec 10833 10666 10834
subst 10777 10780 10532 10830 10835
subst 10777 10532 10518 10549 10836
* 10514 5419
* 10533 10275
= 10839 10571
refl 10838
law 10841
subst 10840 5419 10667 10767 10842
* 0 10275
= 10495 10844
refl 10494
law 10846
subst 10845 8060 10514 10584 10847
subst 10496 10838 10775 10843 10848
subst 10496 10775 10518 10837 10849
subst 10496 10518 10497 10774 10850
subst 10496 10497 10272 10511 10851
= 10492 10844
refl 10309
law 10854
subst 10853 8 8060 10480 10855
subst 10493 10494 10272 10852 10856
mp 10311 5550 5550
intro 10858
intro 10859
mp 10315 5550 10860
intro 10861
dne 10862
mp 10308 10863 5550
subst 10324 10309 10272 10857 10864
mp 10273 5550 10865
intro 10866
mp 10312 10491 10867
intro 10868
dne 10869
intro 10870
* 2363 1063
s 10872
= 545 10873
imp 10874 92
all 10875
imp 10876 92
* 0 10873
+ 10878 136
= 1208 10879
imp 10880 92
all 10881
imp 10882 92
imp 10883 92
imp 10877 10884
imp 10885 92
= 2910 1941
imp 10887 92
all 10888
imp 10889 92
= 193 10380
imp 10891 92
all 10892
imp 10893 92
+ 10385 20
= 1241 10895
imp 10896 92
all 10897
imp 10898 92
imp 10899 92
imp 10894 10900
imp 10901 92
s 1307
* 10903 1208
s 10904
= 10 10905
imp 10906 92
all 10907
imp 10908 92
* 0 10905
+ 10910 8
= 1241 10911
imp 10912 92
all 10913
imp 10914 92
imp 10915 92
imp 10909 10916
imp 10917 92
= 316 10297
imp 10919 92
all 10920
imp 10921 92
= 62 10403
imp 10923 92
all 10924
imp 10925 92
= 0 10297
imp 326 10927
imp 10926 10928
all 10929
imp 10930 92
imp 10922 10931
imp 10932 92
= 0 10498
imp 10933 10934
imp 10933 92
imp 10936 425
imp 10937 92
imp 10935 10938
imp 10939 92
imp 10918 10940
imp 10902 10941
imp 10890 10942
= 1882 1904
imp 10944 92
all 10945
imp 10946 92
= 193 5323
imp 10948 92
all 10949
imp 10950 92
+ 5328 20
= 1598 10952
imp 10953 92
all 10954
imp 10955 92
imp 10956 92
imp 10951 10957
imp 10958 92
s 1658
* 10960 1241
s 10961
= 10 10962
imp 10963 92
all 10964
imp 10965 92
* 0 10962
+ 10967 8
= 1598 10968
imp 10969 92
all 10970
imp 10971 92
imp 10972 92
imp 10966 10973
imp 10974 92
= 316 10403
imp 10976 92
all 10977
imp 10978 92
+ 1896 1208
s 10980
= 62 10981
imp 10982 92
all 10983
imp 10984 92
= 0 10403
imp 326 10986
imp 10985 10987
all 10988
imp 10989 92
imp 10979 10990
imp 10991 92
* 8 10297
= 0 10993
imp 10992 10994
imp 10992 92
imp 10996 425
imp 10997 92
imp 10995 10998
imp 10999 92
imp 10975 11000
imp 10959 11001
imp 10947 11002
all 11003
imp 6078 8053
imp 6063 11005
imp 7433 11006
all 11007
all 11008
spec 11009 151 5550
spec 11004 0 11010
spec 10943 20 11011
mp 10442 11012 5550
mp 10268 11013 5550
mp 10886 11014 5550
mp 10323 10871 11015
intro 11016
+ 10275 0
= 11018 1904
imp 11019 92
all 11020
imp 11021 92
+ 10297 0
= 11023 1933
imp 11024 92
all 11025
imp 11026 92
s 10297
* 11028 1896
s 11029
= 10 11030
imp 11031 92
all 11032
imp 11033 92
* 0 11030
+ 11035 8
= 6234 11036
imp 11037 92
all 11038
imp 11039 92
imp 11040 92
imp 11034 11041
imp 11042 92
= 0 10492
imp 10933 11044
imp 10936 580
imp 11046 92
imp 11045 11047
imp 11048 92
imp 11043 11049
imp 10378 11050
imp 11027 11051
+ 10403 0
= 11053 1896
imp 11054 92
all 11055
imp 11056 92
s 10403
* 11058 6234
s 11059
= 10 11060
imp 11061 92
all 11062
imp 11063 92
* 0 11060
+ 11065 8
= 6432 11066
imp 11067 92
all 11068
imp 11069 92
imp 11070 92
imp 11064 11071
imp 11072 92
imp 11073 11000
imp 10418 11074
imp 11057 11075
all 11076
spec 7754 5418 5550
spec 11077 8 11078
spec 11052 136 11079
+ 1941 734
+ 11081 0
= 11082 1904
imp 11083 92
all 11084
imp 11085 92
= 11018 11081
imp 11087 92
all 11088
imp 11089 92
+ 1904 1307
= 11023 11091
imp 11092 92
all 11093
imp 11094 92
+ 11091 0
= 11096 8
imp 11097 92
all 11098
imp 11099 92
= 11023 8
imp 11101 92
all 11102
imp 11103 92
imp 11100 11104
imp 11095 11105
= 11053 20
imp 11107 92
all 11108
imp 11109 92
= 11053 8
imp 11111 92
all 11112
imp 11113 92
imp 132 11114
imp 11110 11115
all 11116
+ 1820 447
spec 149 5419 5550
spec 11117 11118 11119
spec 11106 1941 11120
= 5419 11118
imp 10704 11104
spec 134 5419 5550
spec 11123 11118 11124
= 0 11081
= 11081 0
+ 54 151
+ 1820 11128
+ 54 733
+ 1941 11130
= 11131 0
+ 54 5418
+ 54 10274
= 11134 255
refl 11133
law 11136
subst 11135 5418 10666 10762 11137
+ 1941 255
+ 54 6901
= 11139 11140
+ 1904 11
+ 8 7049
= 11142 11143
all 11144
spec 37 1820 5550
spec 11145 54 11146
spec 11141 151 11147
subst 11132 11133 10667 11138 11148
= 11081 6901
= 734 0
+ 0 733
= 2916 11152
spec 18 151 5550
spec 11153 54 11154
+ 733 54
= 0 11156
= 11156 0
+ 151 1
s 11159
+ 733 1
s 11161
= 11162 217
add0 151
law 11164
refl 11160
law 11166
subst 11163 11159 151 11165 11167
addS 151 1
law 11169
subst 11158 11160 447 11168 11170
refl 3546
law 11172
subst 11157 3546 447 11171 11173
subst 11151 3546 11128 11155 11174
refl 11118
law 11176
subst 11150 447 11128 11175 11177
subst 11127 11129 10667 11149 11178
subst 11126 11118 10667 11179 11177
subst 10704 10667 11118 11180 10767
mp 11122 11125 11181
mp 11090 11121 11182
= 7049 1904
imp 11184 92
all 11185
imp 11186 92
= 11096 1933
imp 11188 92
all 11189
imp 11190 92
+ 1933 0
= 11192 8
imp 11193 92
all 11194
imp 11195 92
imp 11196 11100
imp 11191 11197
+ 1933 1658
+ 11199 0
= 11200 20
imp 11201 92
all 11202
imp 11203 92
= 11200 8
imp 11205 92
all 11206
imp 11207 92
imp 132 11208
imp 11204 11209
all 11210
spec 149 11118 5550
spec 11211 1941 11212
spec 11198 1941 11213
= 7560 1904
imp 11215 92
all 11216
imp 11217 92
= 11082 5086
imp 11219 92
all 11220
imp 11221 92
= 11096 3899
imp 11223 92
all 11224
imp 11225 92
imp 8779 11100
imp 11226 11227
spec 11211 3907 11212
spec 11228 1941 11229
= 6901 1941
imp 11231 92
all 11232
imp 11233 92
+ 1904 8
= 11096 11235
imp 11236 92
all 11237
imp 11238 92
imp 10454 11239
imp 11187 11240
= 11192 1933
imp 11242 92
all 11243
imp 11244 92
+ 8044 0
+ 1933 8
= 11246 11247
imp 11248 92
all 11249
imp 11250 92
imp 132 11251
imp 11245 11252
all 11253
+ 1896 0
= 11255 136
imp 11256 92
all 11257
imp 11258 92
+ 8181 0
= 11260 159
imp 11261 92
all 11262
imp 11263 92
imp 132 11264
imp 11259 11265
all 11266
all 11267
spec 168 1820 5550
spec 11268 1820 11269
spec 11254 447 11270
spec 11241 1598 11271
spec 110 1820 5550
mp 11234 11272 11273
mp 10442 11274 5550
mp 11222 11230 11275
mp 11218 11276 5550
mp 11086 11214 11277
= 1941 1941
= 1904 0
imp 11280 11196
spec 134 1941 5550
spec 11281 1941 11282
refl 1941
law 11284
mp 11279 11283 11285
mp 11187 11278 11286
mp 11086 11183 11287
mp 11022 11080 11288
mp 10355 11289 5550
mp 10291 11290 5550
mp 10316 11017 11291
intro 11292
* 9 1896
s 11294
= 1622 11295
imp 11296 92
all 11297
imp 11298 92
* 0 11295
+ 11300 733
= 6234 11301
imp 11302 92
all 11303
imp 11304 92
imp 11305 92
imp 11299 11306
imp 11307 92
subst 10302 5419 10667 10767 10764
subst 11127 10667 5419 11309 11179
subst 11308 11118 5419 11310 5550
mp 10291 11293 11311
mp 10273 5550 11312
intro 11313
gen 11314
mp 10270 10271 11315
intro 11316
dne 11317
mp 10256 5550 11318
intro 11319
gen 11320
mp 10245 10255 11321
intro 11322
dne 11323
intro 11324
intro 11325
intro 11326
gen 11327
gen 11328
intro 11329
gen 11330
mp 9969 10228 11331
spec 9945 733 11332
spec 9908 136 11333
spec 9869 0 11334
spec 110 733 5550
mp 9831 11335 11336
mp 5352 11337 5550
mp 5407 11338 5550
intro 11339
intro 11340
intro 11341
intro 11342
intro 11343
intro 11344
intro 11345
gen 11346
gen 11347
gen 11348
gen 11349
gen 11350
gen 11351
gen 11352
gen 11353
gen 11354
gen 11355
mp 5464 9827 11356
intro 11357
imp 431 5523
all 11359
imp 11360 92
imp 4817 11361
= 28 20
imp 11363 92
all 11364
imp 11365 92
imp 431 9617
all 11367
imp 11368 92
imp 4817 11369
imp 11370 92
imp 1143 11371
imp 5650 11372
= 10 937
imp 11374 92
all 11375
imp 11376 92
* 0 937
+ 11378 8
= 1056 11379
imp 11380 92
all 11381
imp 11382 92
imp 11383 92
imp 11377 11384
imp 11385 92
imp 11362 92
imp 11386 11387
imp 2768 11388
all 11389
* 831 733
s 11391
= 10 11392
imp 11393 92
all 11394
imp 11395 92
* 0 11392
+ 11397 8
= 1056 11398
imp 11399 92
all 11400
imp 11401 92
imp 11402 92
imp 11396 11403
imp 11404 92
= 11 261
imp 11406 92
all 11407
imp 11408 92
imp 424 11409
imp 11409 424
imp 11411 92
imp 11410 11412
imp 11413 92
imp 431 11414
all 11415
imp 11416 92
imp 4817 11417
imp 11418 92
imp 11405 11419
imp 4644 11420
all 11421
imp 11390 11422
all 11423
= 5 136
imp 11425 92
all 11426
imp 11427 92
imp 424 4473
imp 4473 424
imp 11430 92
imp 11429 11431
imp 11432 92
imp 431 11433
all 11434
imp 11435 92
imp 4817 11436
imp 11437 92
imp 10002 11438
imp 11428 11439
all 11440
ind 11390
spec 4833 0 5550
mp 431 11443 5550
= 4810 54
imp 11445 92
all 11446
imp 11447 92
= 62 359
imp 11449 92
all 11450
imp 11451 92
= 73 535
imp 11453 92
all 11454
imp 11455 92
* 535 0
= 11457 8
imp 11458 92
all 11459
imp 11460 92
imp 11461 414
imp 11456 11462
* 0 0
spec 4462 0 5550
spec 4461 11464 11465
spec 11463 54 11466
= 11464 11464
spec 11450 0 5550
refl 11464
law 11470
mp 11468 11469 11471
intro 11472
mp 11452 11467 11473
= 545 9231
imp 11475 92
all 11476
imp 11477 92
+ 9236 136
= 1063 11479
imp 11480 92
all 11481
imp 11482 92
imp 11483 92
imp 11478 11484
imp 11485 92
imp 9439 775
imp 11486 11487
spec 9456 8 9494
spec 11488 54 11489
mp 10024 11490 5550
mp 5721 11491 5550
subst 11461 8 54 11492 5550
mp 11448 11474 11493
mp 324 11444 11494
intro 11495
intro 11496
gen 11497
mp 4817 5550 11498
subst 414 8 54 11492 5550
mp 324 11444 11500
intro 11501
dne 11502
intro 11503
mp 11429 5550 11504
= 11 54
imp 11506 92
all 11507
imp 11508 92
spec 9514 0 9515
spec 9513 54 11510
mp 420 5550 5550
intro 11512
intro 11513
mp 430 5550 11514
intro 11515
dne 11516
mp 420 11511 11517
imp 115 132
imp 9400 11519
spec 149 0 5550
spec 148 1 11521
spec 11520 54 11522
mp 4473 11523 5550
mp 9528 11524 9538
mp 11509 11518 11525
mp 320 9505 11526
intro 11527
dne 11528
intro 11529
mp 11430 11505 11530
intro 11531
intro 11532
gen 11533
mp 11435 11499 11534
intro 11535
intro 11536
intro 11537
gen 11538
mp 11441 11442 11539
= 10 5197
imp 11541 92
all 11542
imp 11543 92
+ 5202 8
= 1063 11545
imp 11546 92
all 11547
imp 11548 92
imp 11549 92
imp 11544 11550
imp 11551 92
imp 11552 92
all 11553
imp 1217 92
all 11555
imp 11556 92
= 1241 296
imp 11558 92
all 11559
imp 11560 92
imp 11561 92
imp 285 11562
imp 11563 92
imp 11564 92
all 11565
imp 11566 92
all 11567
spec 313 733 5550
spec 11568 151 11569
spec 11557 8 11570
imp 431 9628
all 11572
imp 11573 92
imp 5253 11574
imp 11575 92
= 193 5212
imp 11577 92
all 11578
imp 11579 92
+ 5217 20
= 1063 11581
imp 11582 92
all 11583
imp 11584 92
imp 11585 92
imp 11580 11586
imp 11587 92
= 448 1056
imp 11589 92
all 11590
imp 11591 92
* 447 1063
s 11593
= 193 11594
imp 11595 92
all 11596
imp 11597 92
* 0 11594
+ 11599 20
= 1208 11600
imp 11601 92
all 11602
imp 11603 92
imp 11604 92
imp 11598 11605
imp 11606 92
* 1318 1063
s 11608
= 10 11609
imp 11610 92
all 11611
imp 11612 92
* 0 11609
+ 11614 8
= 1208 11615
imp 11616 92
all 11617
imp 11618 92
imp 11619 92
imp 11613 11620
imp 11621 92
imp 11622 9791
imp 11607 11623
imp 11592 11624
= 1622 1063
imp 11626 92
all 11627
imp 11628 92
* 734 1208
s 11630
= 193 11631
imp 11632 92
all 11633
imp 11634 92
* 0 11631
+ 11636 20
= 1241 11637
imp 11638 92
all 11639
imp 11640 92
imp 11641 92
imp 11635 11642
imp 11643 92
* 2363 1208
s 11645
= 10 11646
imp 11647 92
all 11648
imp 11649 92
* 0 11646
+ 11651 8
= 1241 11652
imp 11653 92
all 11654
imp 11655 92
imp 11656 92
imp 11650 11657
imp 11658 92
imp 11659 5967
imp 11644 11660
imp 11629 11661
all 11662
* 261 1241
s 11664
= 193 11665
imp 11666 92
all 11667
imp 11668 92
* 0 11665
+ 11670 20
= 1598 11671
imp 11672 92
all 11673
imp 11674 92
imp 11675 92
imp 11669 11676
imp 11677 92
* 392 1241
s 11679
= 10 11680
imp 11681 92
all 11682
imp 11683 92
* 0 11680
+ 11685 8
= 1598 11686
imp 11687 92
all 11688
imp 11689 92
imp 11690 92
imp 11684 11691
imp 11692 92
imp 11693 4225
imp 11678 11694
imp 4301 11695
all 11696
all 11697
spec 11698 20 5550
spec 11663 0 11699
spec 11625 8 11700
mp 757 11701 5550
mp 11552 11702 5550
mp 11588 11703 5550
mp 9597 5550 5550
intro 11705
intro 11706
mp 9599 11704 11707
intro 11708
dne 11709
mp 4221 11710 5550
refl 8
law 11712
subst 580 8 0 11711 11713
= 137 733
imp 11715 92
all 11716
imp 11717 92
= 152 1056
imp 11719 92
all 11720
imp 11721 92
= 10 11594
imp 11723 92
all 11724
imp 11725 92
+ 11599 8
= 1208 11727
imp 11728 92
all 11729
imp 11730 92
imp 11731 92
imp 11726 11732
imp 11733 92
imp 424 9635
imp 9635 424
imp 11736 92
imp 11735 11737
imp 11738 92
imp 431 11739
all 11740
imp 11741 92
imp 4817 11742
imp 11743 92
imp 11734 11744
imp 11722 11745
spec 11746 0 5550
spec 9745 151 9754
mp 5540 11748 9756
mp 757 11749 5550
mp 11718 11747 11750
mp 11552 11751 5550
mp 4817 5550 5550
intro 11753
intro 11754
mp 11370 11752 11755
intro 11756
dne 11757
subst 4817 0 8 11714 11758
mp 5253 5550 11759
intro 11760
mp 9596 5550 5550
intro 11762
intro 11763
mp 9599 11704 11764
intro 11765
dne 11766
mp 4217 11767 5550
subst 580 8 3093 11768 11713
= 266 8
imp 11770 92
all 11771
imp 11772 92
imp 11773 92
spec 5264 0 5550
spec 5263 192 11775
mp 4817 11776 11758
mp 4217 11777 5550
= 545 136
imp 11779 92
all 11780
imp 11781 92
spec 205 20 5550
imp 11773 11782
imp 11782 11773
imp 11785 92
imp 11784 11786
mp 11368 5550 5550
intro 11788
intro 11789
mp 11370 11752 11790
intro 11791
dne 11792
spec 11367 192 11793
mp 4217 11794 5550
mp 11784 5550 5550
intro 11796
intro 11797
mp 11787 11795 11798
intro 11799
dne 11800
mp 11773 11801 5550
mp 11782 11783 11802
intro 11803
mp 11774 11778 11804
subst 4817 3093 8 11769 11805
mp 5253 5550 11806
intro 11807
mp 4221 11761 11808
intro 11809
dne 11810
mp 5253 5550 11811
= 136 9641
imp 5959 11813
= 136 20
imp 5963 11815
imp 11816 92
imp 11814 11817
imp 11818 92
imp 1041 9651
imp 9651 1041
imp 11821 92
imp 11820 11822
imp 11823 92
imp 11819 11824
imp 9640 11825
imp 431 11826
imp 1041 9664
imp 9664 1041
imp 11829 92
imp 11828 11830
imp 11831 92
* 136 734
= 8 11833
imp 9684 11834
= 8 136
imp 9688 11836
imp 11837 92
imp 11835 11838
imp 11839 92
imp 11840 9701
imp 11832 11841
imp 431 11842
all 11843
imp 575 5058
imp 5058 575
imp 11846 92
imp 11845 11847
imp 11848 92
= 316 1658
imp 11850 92
all 11851
imp 11852 92
= 62 1623
imp 11854 92
all 11855
imp 11856 92
= 0 1658
imp 326 11858
imp 11857 11859
all 11860
imp 11861 92
imp 11853 11862
imp 11863 92
* 20 1307
= 8 11865
imp 11864 11866
imp 11864 92
imp 11868 4639
imp 11869 92
imp 11867 11870
imp 11871 92
= 11 1658
imp 11873 92
all 11874
imp 11875 92
imp 424 11876
imp 11876 424
imp 11878 92
imp 11877 11879
imp 11880 92
imp 11872 11881
imp 11849 11882
imp 431 11883
all 11884
all 11885
spec 5308 136 5550
spec 11886 8 11887
spec 11844 20 11888
spec 11827 0 11889
mp 431 11890 5550
imp 431 9640
all 11892
imp 11893 92
imp 5253 11894
= 2916 1063
imp 11896 92
all 11897
imp 11898 92
= 10 11631
imp 11900 92
all 11901
imp 11902 92
+ 11636 8
= 1241 11904
imp 11905 92
all 11906
imp 11907 92
imp 11908 92
imp 11903 11909
imp 11910 92
imp 424 9664
imp 9664 424
imp 11913 92
imp 11912 11914
imp 11915 92
imp 431 11916
all 11917
imp 11918 92
imp 4817 11919
imp 11920 92
imp 11911 11921
imp 11899 11922
spec 11923 8 5550
imp 7578 9749
imp 10446 11925
= 1889 20
imp 11927 92
all 11928
imp 11929 92
imp 132 10458
imp 11930 11931
all 11932
spec 149 136 5550
spec 11933 261 11934
spec 11926 733 11935
spec 126 136 5550
mp 9743 11936 11937
mp 11592 11938 5550
mp 11722 11924 11939
mp 11607 11940 5550
mp 11893 5550 5550
intro 11942
intro 11943
mp 11895 11941 11944
intro 11945
dne 11946
spec 11892 0 11947
mp 431 11948 5550
mp 9617 11891 11949
= 545 11609
imp 11951 92
all 11952
imp 11953 92
+ 11614 136
= 1208 11955
imp 11956 92
all 11957
imp 11958 92
imp 11959 92
imp 11954 11960
imp 11961 92
= 545 11631
imp 11963 92
all 11964
imp 11965 92
+ 11636 136
= 1241 11967
imp 11968 92
all 11969
imp 11970 92
imp 11971 92
imp 11966 11972
imp 11973 92
= 0 9641
imp 5959 11975
imp 5963 580
imp 11977 92
imp 11976 11978
imp 11979 92
imp 11659 11980
imp 11974 11981
imp 11629 11982
= 2910 1208
imp 11984 92
all 11985
imp 11986 92
* 1307 1241
s 11988
= 193 11989
imp 11990 92
all 11991
imp 11992 92
* 0 11989
+ 11994 20
= 1598 11995
imp 11996 92
all 11997
imp 11998 92
imp 11999 92
imp 11993 12000
imp 12001 92
* 10903 1241
s 12003
= 10 12004
imp 12005 92
all 12006
imp 12007 92
* 0 12004
+ 12009 8
= 1598 12010
imp 12011 92
all 12012
imp 12013 92
imp 12014 92
imp 12008 12015
imp 12016 92
* 8 734
= 0 12018
imp 9684 12019
imp 9688 425
imp 12021 92
imp 12020 12022
imp 12023 92
imp 12017 12024
imp 12002 12025
imp 11987 12026
all 12027
spec 6083 136 5550
spec 12028 8 12029
spec 11983 20 12030
mp 11592 12031 5550
mp 11607 12032 5550
mp 11962 12033 5550
mp 9623 11950 12034
intro 12035
gen 12036
mp 11573 11812 12037
intro 12038
mp 11576 5550 12039
intro 12040
gen 12041
mp 11554 11571 12042
intro 12043
dne 12044
intro 12045
intro 12046
gen 12047
intro 12048
gen 12049
mp 11424 11540 12050
spec 11390 8 12051
spec 11373 0 12052
spec 110 8 5550
mp 11366 12053 12054
mp 303 12055 5550
mp 11362 12056 11755
intro 12057
dne 12058
intro 12059
intro 12060
intro 12061
gen 12062
gen 12063
gen 12064
gen 12065
mp 5316 11358 12066
intro 12067
imp 9749 132
imp 9348 12069
spec 148 136 11521
spec 12070 261 12071
mp 5266 5550 5550
intro 12073
intro 12074
mp 5269 5550 12075
intro 12076
dne 12077
mp 5290 5550 5550
intro 12079
intro 12080
mp 5292 5550 12081
intro 12082
dne 12083
mp 5289 12084 5550
subst 414 8 20 12085 5550
mp 575 12078 12086
mp 924 12072 12087
mp 9743 12088 11937
intro 12089
mp 5298 5550 12090
imp 4211 92
subst 580 8 20 12085 11713
mp 5267 5550 5550
intro 12094
intro 12095
mp 5269 5550 12096
intro 12097
dne 12098
= 10 447
imp 12100 92
all 12101
imp 12102 92
spec 608 0 5550
spec 607 136 12104
spec 234 0 5550
spec 233 261 12106
mp 5297 12107 5550
mp 12092 12108 5550
mp 12103 12105 12109
mp 924 12099 12110
subst 414 20 8 12093 12111
mp 424 5550 12112
intro 12113
subst 431 0 261 5550 5550
mp 5285 5550 12115
intro 12116
dne 12117
mp 424 5550 12118
intro 12119
mp 12092 12114 12120
intro 12121
dne 12122
intro 12123
mp 5299 12091 12124
intro 12125
mp 5302 5550 12126
intro 12127
spec 134 0 5550
spec 133 261 12129
imp 4210 4211
imp 4211 4210
imp 12132 92
imp 12131 12133
spec 5245 0 5550
spec 5244 261 12135
mp 431 12136 5550
mp 5285 12137 5550
mp 12131 5550 5550
intro 12139
intro 12140
mp 12134 12138 12141
intro 12142
dne 12143
* 136 447
= 62 12145
imp 12146 92
all 12147
imp 12148 92
imp 576 4210
imp 12149 12150
imp 12150 12149
imp 12152 92
imp 12151 12153
= 73 768
imp 12155 92
all 12156
imp 12157 92
= 73 151
imp 12159 92
all 12160
imp 12161 92
imp 12162 92
imp 12163 414
imp 12158 12164
imp 12164 12158
imp 12166 92
imp 12165 12167
imp 12168 92
imp 586 12169
spec 4808 0 5550
spec 4807 20 12171
spec 12170 261 12172
mp 431 12173 5550
mp 12151 5550 5550
intro 12175
intro 12176
mp 12154 12174 12177
intro 12178
dne 12179
mp 5288 5550 5550
intro 12181
intro 12182
mp 5292 5550 12183
intro 12184
dne 12185
mp 5285 12186 5550
subst 414 8 5286 12187 5550
mp 12149 12180 12188
mp 576 12189 5550
mp 4210 12144 12190
mp 4211 12130 12191
mp 5297 5550 12192
intro 12193
mp 575 12078 5550
mp 924 12072 12195
mp 9743 12196 11937
mp 5297 5550 12197
intro 12198
mp 576 12194 12199
intro 12200
dne 12201
intro 12202
mp 5298 5550 12203
subst 580 8 5286 12187 11713
imp 12162 12158
spec 882 0 5550
spec 881 20 12207
spec 12206 261 12208
mp 575 12209 12111
subst 414 5286 8 12205 12210
mp 424 5550 12211
intro 12212
* 151 734
= 62 12214
imp 12215 92
all 12216
imp 12217 92
subst 425 0 261 5550 10059
* 734 0
= 12220 8
imp 12221 92
all 12222
imp 12223 92
* 261 20
= 1784 0
+ 20 4726
= 0 12145
= 12145 0
+ 54 136
* 20 12230
* 136 11128
= 12232 0
* 20 54
+ 12234 4726
* 136 54
* 136 151
+ 12236 12237
+ 0 12237
= 12238 12239
spec 56 20 5550
refl 12235
law 12242
subst 12240 12234 20 12241 12243
* 136 255
+ 12236 670
= 12245 12246
* 151 11
+ 768 4568
= 12248 12249
all 12250
spec 77 20 5550
spec 12251 54 12252
spec 12247 136 12253
subst 12233 12235 12227 12244 12254
= 12145 670
= 447 0
+ 136 54
+ 0 151
= 152 12259
spec 18 136 5550
spec 12260 54 12261
= 0 3546
= 3546 0
+ 136 1
s 12265
= 11160 217
add0 136
law 12268
refl 12266
law 12270
subst 12267 12265 136 12269 12271
addS 136 1
law 12273
subst 12264 12266 261 12272 12274
refl 12258
law 12276
subst 12263 12258 261 12275 12277
subst 12257 12258 12230 12262 12278
refl 5286
law 12280
subst 12256 261 12230 12279 12281
subst 12229 12231 12227 12255 12282
subst 12228 5286 12227 12283 12281
* 12230 20
* 11128 136
= 12286 0
+ 4035 640
+ 5181 758
= 12289 0
+ 20 640
+ 136 758
= 12292 137
= 4568 10521
spec 69 136 5550
spec 12294 20 12295
refl 12291
law 12297
subst 12293 640 4726 12296 12298
+ 0 758
= 12289 12300
spec 59 20 5550
refl 12288
law 12303
subst 12301 4035 20 12302 12304
subst 12290 12291 12227 12299 12305
* 11128 0
+ 58 4568
= 12307 12308
+ 54 8
* 12310 0
+ 58 62
= 12311 12312
all 12313
spec 83 54 5550
spec 12314 136 12315
spec 12309 20 12316
subst 12287 12288 12227 12306 12317
= 1784 1475
refl 12225
law 12320
subst 12319 261 12230 12279 12321
subst 12226 12285 12227 12318 12322
subst 12226 12227 5286 12284 12323
= 12225 12225
= 742 1784
imp 12326 92
spec 12327 20 5550
mp 12325 12328 12321
intro 12329
subst 12224 12225 5286 12324 12330
subst 12218 261 0 12219 12331
subst 414 5286 8 12205 12332
mp 424 5550 12333
intro 12334
mp 12092 12213 12335
intro 12336
dne 12337
intro 12338
mp 5299 12204 12339
intro 12340
mp 5302 5550 12341
intro 12342
mp 5289 12128 12343
intro 12344
dne 12345
intro 12346
intro 12347
intro 12348
gen 12349
gen 12350
gen 12351
gen 12352
mp 5309 12068 12353
intro 12354
= 4810 151
imp 12356 92
all 12357
imp 12358 92
imp 12359 92
imp 431 12360
spec 12361 0 5550
mp 431 12362 5550
imp 424 425
imp 425 424
imp 12365 92
imp 12364 12366
spec 5244 8 12135
mp 431 12368 5550
mp 586 12369 5550
mp 12364 5550 5550
intro 12371
intro 12372
mp 12367 12370 12373
intro 12374
dne 12375
mp 424 12376 5550
mp 425 5550 12377
intro 12378
imp 576 424
imp 4767 12380
imp 12380 4767
imp 12382 92
imp 12381 12383
spec 12170 8 12172
mp 431 12385 5550
mp 12381 5550 5550
intro 12387
intro 12388
mp 12384 12386 12389
intro 12390
dne 12391
spec 11463 72 11466
mp 11452 12393 11473
mp 5257 12394 5550
mp 4767 12392 12395
mp 576 12396 5550
mp 424 12379 12397
intro 12398
dne 12399
mp 575 5550 12400
intro 12401
mp 575 5550 5550
intro 12403
mp 576 12402 12404
intro 12405
dne 12406
= 11457 151
imp 12408 92
all 12409
imp 12410 92
= 11457 758
imp 12412 92
all 12413
* 3707 0
= 12415 733
imp 12416 92
all 12417
imp 12418 92
= 73 3362
= 20 136
imp 4702 12421
imp 12421 4702
imp 12423 92
imp 12422 12424
= 136 0
imp 5025 12426
imp 12426 5025
imp 12428 92
imp 12427 12429
imp 12430 92
imp 431 12431
imp 9612 12432
spec 5245 20 5550
spec 12433 136 12434
mp 4798 12435 5550
mp 9612 12436 5550
mp 12422 5550 5550
intro 12438
intro 12439
mp 12425 12437 12440
intro 12441
dne 12442
mp 4702 12443 5550
mp 12421 5550 12444
intro 12445
= 670 4721
imp 12447 92
all 12448
imp 12449 92
imp 4799 4702
imp 12450 12451
imp 12451 12450
imp 12453 92
imp 12452 12454
imp 4593 92
imp 12456 5025
imp 5139 12457
imp 12457 5139
imp 12459 92
imp 12458 12460
imp 12461 92
imp 9612 12462
= 4536 72
imp 12464 92
all 12465
imp 12466 92
= 4536 20
imp 12468 92
all 12469
imp 12470 92
imp 12471 92
imp 12472 4937
imp 12467 12473
imp 12473 12467
imp 12475 92
imp 12474 12476
imp 12477 92
imp 4901 12478
all 12479
spec 4808 20 5550
spec 12480 8 12481
spec 12463 136 12482
mp 4798 12483 5550
mp 12452 5550 5550
intro 12485
intro 12486
mp 12455 12484 12487
intro 12488
dne 12489
spec 12448 0 5550
mp 12420 12491 5550
intro 12492
mp 12450 12490 12493
mp 4799 12494 5550
mp 4702 12446 12495
intro 12496
dne 12497
mp 875 5550 12498
intro 12499
mp 875 5550 5550
intro 12501
mp 4799 12500 12502
intro 12503
dne 12504
* 151 151
* 12506 0
= 12507 1056
imp 12508 92
all 12509
imp 12510 92
spec 12509 0 5550
* 12506 8
= 12513 0
* 136 670
* 151 768
= 12516 0
= 12516 4568
refl 12515
law 12519
subst 12518 670 20 5550 12520
subst 12517 640 733 5550 12521
* 0 3707
= 0 12516
* 136 1475
* 8 151
* 151 12526
= 12527 0
* 1475 136
* 12526 0
* 8 4568
= 12530 12531
spec 88 136 10574
spec 12532 136 12533
* 670 136
* 768 151
= 12536 10521
spec 12294 0 12295
refl 12535
law 12539
subst 12537 670 1475 12538 12540
= 0 12536
* 768 0
* 151 62
= 12543 12544
* 4534 0
* 733 62
= 12546 12547
all 12548
spec 89 136 5550
spec 12549 0 12550
spec 12545 136 12551
subst 12542 12535 12525 12552 12540
subst 12528 12535 12529 12541 12553
subst 12528 12529 12523 12534 12554
subst 12518 670 1475 12538 12520
subst 12517 12525 12523 12555 12556
subst 12524 12515 12523 12557 12520
* 151 4568
= 12507 12559
spec 12549 136 12550
spec 12560 0 12561
subst 12514 12515 12525 12556 12562
subst 12514 12525 12523 12555 12563
subst 12514 12523 12515 12558 12564
subst 12514 12515 733 12522 12565
mp 12416 12512 12566
intro 12567
mp 12511 5550 12568
intro 12569
gen 12570
mp 874 12505 12571
intro 12572
dne 12573
intro 12574
= 136 217
imp 12576 92
all 12577
spec 222 20 5550
= 1 20
= 1 0
imp 12581 92
imp 511 12582
spec 213 1 5550
spec 12583 20 12584
spec 126 54 5550
mp 711 9040 12586
mp 4792 5550 5550
intro 12588
intro 12589
mp 4797 5550 12590
intro 12591
dne 12592
mp 4792 12587 12593
mp 635 12585 12594
subst 668 20 1 5550 10336
mp 12580 12595 12596
intro 12597
mp 4689 12579 12598
= 172 4721
* 172 217
* 4721 217
= 12601 12602
* 170 217
* 1315 217
= 12604 12605
= 170 1315
imp 12606 12607
* 1555 217
= 12609 245
= 1555 8
imp 12610 12611
all 12612
spec 253 172 5550
spec 12613 4721 12614
spec 12608 0 12615
* 170 0
* 1315 0
= 12617 12618
* 170 151
= 12620 0
* 3707 8
* 4721 136
* 12506 20
= 12624 0
* 733 151
* 1056 733
= 12627 0
* 640 151
* 758 733
= 12630 0
* 20 12237
* 1315 151
= 0 12633
= 12633 0
* 20 758
* 136 12626
= 12637 670
= 4536 10622
spec 69 151 5550
spec 12639 136 12640
refl 12636
law 12642
subst 12638 758 12237 12641 12643
* 136 4536
= 12618 12645
all 12545
spec 89 20 5550
spec 12647 151 12648
spec 12646 136 12649
subst 12635 12636 12632 12644 12650
refl 12623
law 12652
subst 12634 12623 12632 12651 12653
* 4726 151
* 12237 0
* 136 4568
= 12656 12657
spec 12647 136 12648
spec 12658 151 12659
= 12630 10622
refl 12629
law 12662
subst 12661 640 4726 12296 12663
subst 12631 12655 12632 12660 12664
subst 12631 12632 12623 12654 12665
= 12627 10622
= 0 758
refl 640
law 12669
subst 12668 640 733 5550 12670
refl 12626
law 12672
subst 12667 733 640 12671 12673
subst 12628 12629 12623 12666 12674
subst 12625 12626 12623 12675 5550
* 8 3707
= 0 12624
* 136 3362
* 151 4721
= 12680 0
* 3362 136
* 4721 0
* 20 4568
= 12683 12684
* 172 0
* 136 62
= 12686 12687
all 12688
spec 89 8 5550
spec 12689 136 12690
spec 12685 136 12691
* 172 136
= 12620 10521
spec 12294 8 12295
refl 12693
law 12696
subst 12694 172 3362 12695 12697
= 0 12620
* 151 73
= 12617 12700
spec 12549 8 12550
spec 12701 136 12702
subst 12699 12693 12679 12703 12697
subst 12681 12693 12682 12698 12704
subst 12681 12682 12677 12692 12705
* 136 172
* 151 170
= 12708 4568
refl 12707
law 12710
subst 12709 172 3362 12695 12711
spec 12560 8 12561
subst 12625 12707 12679 12712 12713
subst 12625 12679 12677 12706 12714
refl 12622
law 12716
subst 12678 12622 12677 12715 12717
subst 12621 12682 12677 12692 12698
subst 12621 12677 12622 12718 12719
subst 12621 12622 12623 12676 12720
subst 12619 136 217 5550 12721
mp 12603 12616 12722
mp 12600 5550 12723
intro 12724
gen 12725
mp 12578 12599 12726
intro 12727
dne 12728
mp 12420 12575 12729
mp 12419 5550 12730
intro 12731
gen 12732
mp 12414 5550 12733
intro 12734
dne 12735
mp 12411 5550 12736
intro 12737
gen 12738
mp 574 12407 12739
intro 12740
dne 12741
mp 5250 12363 12742
mp 92 5550 12743
intro 12744
spec 12160 0 5550
= 20 217
imp 12747 92
all 12748
spec 222 8 5550
= 1 8
spec 12583 8 12584
spec 9034 8 9039
mp 711 12753 12586
mp 441 12754 9523
mp 456 12752 12755
subst 580 8 1 5550 11713
mp 12751 12756 12757
intro 12758
mp 503 12750 12759
= 72 151
* 72 217
* 151 217
= 12762 12763
* 640 217
* 733 217
= 12765 12766
= 640 733
imp 12767 12768
* 758 217
= 12770 245
= 758 8
imp 12771 12772
all 12773
spec 253 72 5550
spec 12774 151 12775
spec 12769 0 12776
= 4680 4536
* 640 136
= 12779 0
* 535 8
* 3707 20
= 12782 0
= 12626 4536
subst 668 20 136 5550 10336
refl 758
law 12786
subst 12784 136 20 12785 12787
subst 12783 758 170 12788 5550
* 8 535
= 0 12782
* 8 20
* 20 12792
* 136 4726
= 12794 0
* 12792 20
* 4726 0
* 20 670
= 12797 12798
spec 12689 20 12690
spec 12799 20 12800
* 72 20
= 12779 1475
= 670 1475
spec 69 20 5550
spec 12804 8 12805
refl 12802
law 12807
subst 12803 72 12792 12806 12808
= 0 12779
* 136 73
= 4680 12811
spec 12647 8 12648
spec 12812 20 12813
subst 12810 12802 12793 12814 12808
subst 12795 12802 12796 12809 12815
subst 12795 12796 12790 12801 12816
* 20 72
* 136 640
= 12819 670
refl 12818
law 12821
subst 12820 72 12792 12806 12822
= 12415 12515
spec 12647 20 12648
spec 12824 8 12825
subst 12783 12818 12793 12823 12826
subst 12783 12793 12790 12817 12827
refl 12781
law 12829
subst 12791 12781 12790 12828 12830
subst 12780 12796 12790 12801 12809
subst 12780 12790 12781 12831 12832
subst 12780 12781 170 12789 12833
subst 12778 20 217 5550 12834
mp 12764 12777 12835
mp 12761 5550 12836
intro 12837
gen 12838
mp 12749 12760 12839
intro 12840
dne 12841
mp 572 12746 12842
intro 12843
subst 928 8 20 5550 12844
mp 4702 5550 12845
mp 92 5550 12846
intro 12847
gen 12848
mp 5256 5550 12849
intro 12850
dne 12851
mp 92 5550 12852
intro 12853
mp 483 12745 12854
intro 12855
dne 12856
intro 12857
intro 12858
gen 12859
intro 12860
intro 12861
intro 12862
gen 12863
gen 12864
mp 5265 12355 12865
intro 12866
mp 428 5550 5550
intro 12868
intro 12869
mp 430 5550 12870
intro 12871
dne 12872
spec 427 8 12873
mp 414 12874 5550
= 54 8
= 54 0
imp 12877 92
imp 420 12878
spec 213 54 5550
spec 12879 8 12880
mp 441 12881 9523
subst 580 8 54 5550 11713
mp 12876 12882 12883
intro 12884
mp 416 12875 12885
intro 12886
mp 5239 5550 12887
spec 95 8 5550
subst 4458 8 0 5550 12889
intro 12890
mp 4739 12888 12891
intro 12892
intro 12893
intro 12894
gen 12895
gen 12896
mp 5246 12867 12897
intro 12898
imp 1143 511
imp 5650 12900
imp 11386 511
imp 2768 12902
all 12903
imp 11405 511
imp 4644 12905
all 12906
imp 12904 12907
all 12908
imp 10002 511
imp 11428 12910
all 12911
ind 12904
spec 259 1 5550
subst 511 54 0 10060 12914
intro 12915
intro 12916
gen 12917
mp 12912 12913 12918
imp 9791 511
imp 456 12920
imp 5967 511
imp 456 12922
all 12923
spec 5179 20 5550
spec 12924 0 12925
spec 12921 8 12926
imp 11734 511
imp 11722 12928
spec 12929 0 5550
mp 11718 12930 11750
mp 11552 12931 5550
mp 511 12927 12932
mp 9600 12933 11704
mp 456 5550 12934
intro 12935
gen 12936
mp 11554 11571 12937
intro 12938
dne 12939
intro 12940
intro 12941
gen 12942
intro 12943
gen 12944
mp 12909 12919 12945
spec 12904 8 12946
spec 12901 0 12947
mp 11366 12948 12054
mp 303 12949 5550
intro 12950
intro 12951
intro 12952
gen 12953
gen 12954
gen 12955
gen 12956
mp 5238 12899 12957
intro 12958
mp 4222 5550 5550
intro 12960
intro 12961
mp 4224 5550 12962
intro 12963
dne 12964
mp 4221 12965 5550
subst 425 0 8 12966 10059
subst 511 8 0 12967 5550
mp 511 5550 12968
intro 12969
mp 4220 5550 5550
intro 12971
intro 12972
mp 4224 5550 12973
intro 12974
dne 12975
mp 4217 12976 5550
subst 425 0 4218 12977 10059
= 255 261
imp 12979 92
all 12980
imp 12981 92
= 255 172
imp 12983 92
all 12984
imp 12985 92
imp 511 12986
imp 635 12987
spec 870 8 5550
spec 12988 192 12989
mp 456 12990 5550
spec 259 20 5550
mp 12982 12991 12992
subst 511 4218 0 12978 12993
mp 511 5550 12994
intro 12995
mp 4221 12970 12996
intro 12997
dne 12998
intro 12999
intro 13000
gen 13001
gen 13002
gen 13003
mp 5180 12959 13004
intro 13005
= 73 1
imp 13007 92
imp 216 9749
imp 4937 13009
spec 521 136 5550
spec 13010 73 13011
= 640 151
= 11 3897
imp 13014 92
all 13015
imp 13016 92
imp 4706 13017
imp 13017 4706
imp 13019 92
imp 13018 13020
imp 13021 92
imp 431 13022
all 13023
= 11 1208
imp 13025 92
all 13026
imp 13027 92
imp 928 13028
imp 13028 928
imp 13030 92
imp 13029 13031
imp 13032 92
imp 431 13033
all 13034
+ 5337 0
= 13036 1063
imp 13037 92
all 13038
imp 13039 92
imp 13040 215
= 6375 5043
imp 13042 92
all 13043
imp 13044 92
= 5412 6393
= 193 6441
imp 13047 92
all 13048
imp 13049 92
imp 13050 1618
all 13051
all 13052
* 8092 8
s 13054
= 1622 13055
imp 13056 92
all 13057
imp 13058 92
* 0 13055
+ 13060 733
= 20 13061
imp 13062 92
all 13063
imp 13064 92
imp 13065 92
imp 13059 13066
imp 13067 92
imp 13068 92
imp 13053 13069
imp 13070 92
imp 13071 92
imp 823 13072
imp 13073 92
imp 13074 92
all 13075
imp 13076 92
imp 13077 92
all 13078
imp 13079 92
= 448 1907
imp 13081 92
all 13082
imp 13083 92
+ 1912 151
= 20 13085
imp 13086 92
all 13087
imp 13088 92
imp 13089 92
imp 13084 13090
imp 13091 92
imp 13092 92
imp 1903 13093
imp 13094 92
imp 13095 92
imp 823 13096
imp 13097 92
imp 13098 92
all 13099
imp 13100 92
imp 13101 92
all 13102
imp 13103 92
imp 13104 2338
imp 13105 92
imp 13106 92
imp 13080 13107
imp 13108 92
imp 13109 92
imp 13046 13110
imp 13111 92
imp 13112 92
all 13113
imp 13114 92
imp 13115 92
all 13116
imp 13117 92
imp 13118 92
all 13119
imp 13120 92
imp 13121 92
all 13122
imp 13123 92
imp 13045 13124
imp 13125 92
imp 13041 13126
imp 13127 92
= 4536 768
imp 13129 92
all 13130
imp 13131 92
imp 13128 13132
imp 13035 13133
imp 13024 13134
imp 13013 13135
imp 6370 13136
imp 6374 13137
imp 1893 13138
= 768 733
imp 6339 6354
imp 6354 6339
imp 13142 92
imp 13141 13143
imp 13144 92
imp 431 13145
all 13146
imp 4706 6343
imp 6343 4706
imp 13149 92
imp 13148 13150
imp 13151 92
imp 431 13152
all 13153
imp 6226 215
imp 6305 2338
imp 13156 92
imp 13157 92
imp 6270 13158
imp 13159 92
imp 13160 92
imp 6233 13161
imp 13162 92
imp 13163 92
all 13164
imp 13165 92
imp 13166 92
all 13167
imp 13168 92
imp 13169 92
all 13170
imp 13171 92
imp 13172 92
all 13173
imp 13174 92
imp 6232 13175
imp 13176 92
imp 13155 13177
imp 13178 92
= 7703 4534
imp 13180 92
all 13181
imp 13182 92
imp 13179 13183
imp 13154 13184
imp 13147 13185
imp 13140 13186
imp 6390 13187
imp 6220 13188
imp 6379 13189
all 13190
= 72 1056
imp 6408 6397
imp 6397 6408
imp 13194 92
imp 13193 13195
imp 13196 92
imp 431 13197
all 13198
imp 1041 6412
imp 6412 1041
imp 13201 92
imp 13200 13202
imp 13203 92
imp 431 13204
all 13205
= 7830 172
imp 13207 92
all 13208
imp 13209 92
imp 6528 13210
imp 13206 13211
imp 13199 13212
imp 13192 13213
imp 6556 13214
imp 6532 13215
imp 6383 13216
all 13217
all 13218
imp 928 6561
imp 6561 928
imp 13221 92
imp 13220 13222
imp 13223 92
imp 431 13224
all 13225
imp 1041 6576
imp 6576 1041
imp 13228 92
imp 13227 13229
imp 13230 92
imp 431 13231
all 13232
imp 6693 5139
imp 13233 13234
imp 13226 13235
imp 5042 13236
imp 5041 13237
imp 920 13238
imp 6549 13239
all 13240
all 13241
all 13242
+ 1941 1056
= 11 13244
imp 13245 92
all 13246
imp 13247 92
imp 928 13248
imp 13248 928
imp 13250 92
imp 13249 13251
imp 13252 92
imp 431 13253
all 13254
+ 1820 733
s 13256
+ 13257 0
= 13258 1820
imp 13259 92
all 13260
imp 13261 92
imp 13262 215
= 6752 13256
imp 13264 92
all 13265
imp 13266 92
+ 1933 1208
= 6757 13268
+ 6759 1904
= 193 13270
imp 13271 92
all 13272
imp 13273 92
imp 13274 1618
all 13275
all 13276
+ 6432 1820
s 13278
* 13279 8
s 13280
= 1622 13281
imp 13282 92
all 13283
imp 13284 92
* 0 13281
+ 13286 733
= 20 13287
imp 13288 92
all 13289
imp 13290 92
imp 13291 92
imp 13285 13292
imp 13293 92
imp 13294 92
imp 13277 13295
imp 13296 92
imp 13297 92
imp 823 13298
imp 13299 92
imp 13300 92
all 13301
imp 13302 92
imp 13303 92
all 13304
imp 13305 92
imp 13306 6833
imp 13307 92
imp 13308 92
imp 13269 13309
imp 13310 92
imp 13311 92
all 13312
imp 13313 92
imp 13314 92
all 13315
imp 13316 92
imp 13317 92
all 13318
imp 13319 92
imp 13320 92
all 13321
imp 13322 92
imp 13267 13323
imp 13324 92
imp 13263 13325
imp 13326 92
imp 13327 5139
imp 6745 13328
imp 13255 13329
imp 5042 13330
imp 5041 13331
imp 920 13332
imp 10359 13333
all 13334
all 13335
all 13336
all 13337
spec 5151 733 5550
spec 13338 151 13339
spec 13243 136 13340
spec 13219 20 13341
spec 13191 8 13342
spec 13139 0 13343
mp 2920 13344 5550
mp 920 13345 5550
mp 5041 13346 5550
mp 5042 13347 5550
mp 5054 13348 5550
mp 5065 13349 5550
mp 5135 13350 5550
mp 5139 13012 13351
= 1 73
spec 12583 73 12584
= 255 768
imp 13355 92
all 13356
imp 13357 92
imp 511 13358
imp 920 13359
spec 870 20 5550
spec 13360 0 13361
mp 635 13362 5550
imp 13128 511
imp 13045 13364
= 28 3897
imp 13366 92
all 13367
imp 13368 92
= 6222 20
imp 13370 92
all 13371
imp 13372 92
imp 13373 215
= 1818 3907
imp 6270 2455
imp 13376 92
imp 13377 92
imp 13375 13378
imp 13379 92
imp 13380 92
all 13381
imp 13382 92
imp 13383 92
all 13384
imp 13385 92
imp 13386 92
all 13387
imp 13388 92
imp 13389 92
all 13390
imp 13391 92
imp 13369 13392
imp 13393 92
imp 13374 13394
imp 13395 92
imp 13396 511
imp 13369 13397
all 13398
spec 5156 2406 5550
spec 13399 733 13400
spec 13365 0 13401
imp 10468 10468
imp 9835 13403
= 6228 20
imp 13405 92
all 13406
imp 13407 92
= 6228 8
imp 13409 92
all 13410
imp 13411 92
imp 132 13412
imp 13408 13413
all 13414
spec 149 733 5550
spec 13415 733 13416
spec 13404 2406 13417
mp 9831 13418 11336
+ 1063 8
= 6375 13420
imp 13421 92
all 13422
imp 13423 92
spec 121 733 5550
spec 13424 151 13425
mp 5076 13419 13426
mp 5076 13402 13427
mp 5135 13428 5550
mp 511 13363 13429
mp 12986 13354 13430
= 0 172
refl 73
law 13433
subst 13432 73 1 5550 13434
mp 13353 13431 13435
intro 13436
mp 13008 13352 13437
intro 13438
intro 13439
intro 13440
intro 13441
intro 13442
intro 13443
intro 13444
intro 13445
gen 13446
gen 13447
gen 13448
gen 13449
gen 13450
gen 13451
mp 5175 13006 13452
intro 13453
imp 1657 5632
imp 13455 92
imp 13456 92
imp 823 13457
imp 13458 92
imp 13459 92
all 13460
imp 13461 92
imp 13462 92
all 13463
imp 13464 92
imp 13465 92
all 13466
spec 1816 136 5550
imp 1719 92
all 13469
spec 1816 20 5550
= 1 151
imp 13472 92
= 5 733
imp 13474 92
all 13475
imp 13476 92
imp 12582 511
imp 115 13478
spec 234 1 5550
spec 13479 151 13480
spec 115 151 5550
mp 13477 13481 13482
= 545 2233
imp 13484 92
all 13485
imp 13486 92
+ 2238 136
= 20 13488
imp 13489 92
all 13490
imp 13491 92
imp 13492 92
imp 13487 13493
imp 13494 92
imp 13495 92
imp 2230 13496
imp 13497 92
imp 13498 92
imp 823 13499
imp 13500 92
imp 13501 92
all 13502
imp 13503 92
imp 13504 92
all 13505
imp 13506 92
imp 13507 511
spec 2446 1056 5550
spec 13508 20 13509
mp 1855 13510 5550
mp 635 12585 13511
mp 12580 13512 12596
intro 13513
= 85 1
subst 4895 151 1 5550 8560
* 72 1
= 13517 0
* 67 1
mul0 67
law 13520
* 0 1
= 13517 13522
* 0 20
= 73 13524
spec 69 8 5550
spec 13525 0 13526
refl 1720
law 13528
subst 13523 62 67 13527 13529
subst 13518 13519 1 13521 13530
subst 13515 1 151 13516 13531
* 72 733
= 0 13533
= 7717 1063
imp 13535 92
all 13536
imp 13537 92
= 733 1
imp 13538 13539
= 5412 1820
= 1622 6280
imp 13542 92
all 13543
imp 13544 92
+ 6285 733
= 20 13546
imp 13547 92
all 13548
imp 13549 92
imp 13550 92
imp 13545 13551
imp 13552 92
imp 13553 92
imp 6277 13554
imp 13555 92
imp 13556 92
imp 823 13557
imp 13558 92
imp 13559 92
all 13560
imp 13561 92
imp 13562 92
all 13563
imp 13564 92
* 62 1241
= 13566 20
imp 13567 92
imp 1719 13568
imp 13569 92
imp 13570 92
imp 13104 13571
imp 13572 92
imp 13573 92
imp 13565 13574
imp 13575 92
imp 13576 92
imp 13541 13577
imp 13578 92
imp 13579 92
all 13580
imp 13581 92
imp 13582 92
all 13583
imp 13584 92
imp 13585 92
all 13586
imp 13587 92
imp 13588 92
all 13589
imp 13590 92
imp 6379 13591
imp 13592 92
imp 13540 13593
imp 13594 92
= 1558 1063
= 2910 2233
imp 13597 92
all 13598
imp 13599 92
+ 2238 1056
= 20 13601
imp 13602 92
all 13603
imp 13604 92
imp 13605 92
imp 13600 13606
imp 13607 92
imp 13608 92
imp 2230 13609
imp 13610 92
imp 13611 92
imp 823 13612
imp 13613 92
imp 13614 92
all 13615
imp 13616 92
imp 13617 92
all 13618
imp 13619 92
* 73 733
= 13621 136
imp 13465 13622
imp 1855 13623
imp 13620 13624
imp 13596 13625
imp 13595 13626
= 7840 1208
imp 13628 92
all 13629
imp 13630 92
= 1056 1
imp 13631 13632
= 6104 1941
= 1622 6479
imp 13635 92
all 13636
imp 13637 92
+ 6484 733
= 20 13639
imp 13640 92
all 13641
imp 13642 92
imp 13643 92
imp 13638 13644
imp 13645 92
imp 13646 92
imp 6476 13647
imp 13648 92
imp 13649 92
imp 823 13650
imp 13651 92
imp 13652 92
all 13653
imp 13654 92
imp 13655 92
all 13656
imp 13657 92
* 62 1598
= 13659 20
imp 13660 92
imp 1719 13661
imp 13662 92
imp 13663 92
imp 6305 13664
imp 13665 92
imp 13666 92
imp 13658 13667
imp 13668 92
imp 13669 92
imp 13634 13670
imp 13671 92
imp 13672 92
all 13673
imp 13674 92
imp 13675 92
all 13676
imp 13677 92
imp 13678 92
all 13679
imp 13680 92
imp 13681 92
all 13682
imp 13683 92
imp 6383 13684
imp 13685 92
imp 13633 13686
imp 13687 92
+ 1063 733
= 13689 1208
= 1882 2198
imp 13691 92
all 13692
imp 13693 92
+ 2203 1063
= 20 13695
imp 13696 92
all 13697
imp 13698 92
imp 13699 92
imp 13694 13700
imp 13701 92
imp 13702 92
imp 2195 13703
imp 13704 92
imp 13705 92
imp 823 13706
imp 13707 92
imp 13708 92
all 13709
imp 13710 92
imp 13711 92
all 13712
imp 13713 92
= 545 1625
imp 13715 92
all 13716
imp 13717 92
+ 1630 136
= 20 13719
imp 13720 92
all 13721
imp 13722 92
imp 13723 92
imp 13718 13724
imp 13725 92
imp 13726 92
imp 1621 13727
imp 13728 92
imp 13729 92
imp 823 13730
imp 13731 92
imp 13732 92
all 13733
imp 13734 92
imp 13735 92
all 13736
imp 13737 92
= 3102 151
imp 13738 13739
imp 2258 13740
imp 13714 13741
imp 13690 13742
imp 13688 13743
all 13744
= 7940 1241
imp 13746 92
all 13747
imp 13748 92
= 1063 1
imp 13749 13750
= 6153 1904
= 1622 6644
imp 13753 92
all 13754
imp 13755 92
+ 6649 733
= 20 13757
imp 13758 92
all 13759
imp 13760 92
imp 13761 92
imp 13756 13762
imp 13763 92
imp 13764 92
imp 6641 13765
imp 13766 92
imp 13767 92
imp 823 13768
imp 13769 92
imp 13770 92
all 13771
imp 13772 92
imp 13773 92
all 13774
imp 13775 92
* 62 1820
= 13777 20
imp 13778 92
imp 1719 13779
imp 13780 92
imp 13781 92
imp 6504 13782
imp 13783 92
imp 13784 92
imp 13776 13785
imp 13786 92
imp 13787 92
imp 13752 13788
imp 13789 92
imp 13790 92
all 13791
imp 13792 92
imp 13793 92
all 13794
imp 13795 92
imp 13796 92
all 13797
imp 13798 92
imp 13799 92
all 13800
imp 13801 92
imp 6549 13802
imp 13803 92
imp 13751 13804
imp 13805 92
= 1547 1241
= 545 1830
imp 13808 92
all 13809
imp 13810 92
+ 1835 136
= 20 13812
imp 13813 92
all 13814
imp 13815 92
imp 13816 92
imp 13811 13817
imp 13818 92
imp 13819 92
imp 1827 13820
imp 13821 92
imp 13822 92
imp 823 13823
imp 13824 92
imp 13825 92
all 13826
imp 13827 92
imp 13828 92
all 13829
imp 13830 92
imp 13831 6307
imp 2970 13832
imp 2946 13833
imp 13807 13834
imp 13806 13835
all 13836
all 13837
+ 2196 0
= 13839 1598
imp 13840 92
all 13841
imp 13842 92
= 1208 1
imp 13843 13844
= 6596 1933
= 1622 6805
imp 13847 92
all 13848
imp 13849 92
+ 6810 733
= 20 13851
imp 13852 92
all 13853
imp 13854 92
imp 13855 92
imp 13850 13856
imp 13857 92
imp 13858 92
imp 6802 13859
imp 13860 92
imp 13861 92
imp 823 13862
imp 13863 92
imp 13864 92
all 13865
imp 13866 92
imp 13867 92
all 13868
imp 13869 92
* 62 1941
= 13871 20
imp 13872 92
imp 1719 13873
imp 13874 92
imp 13875 92
imp 6669 13876
imp 13877 92
imp 13878 92
imp 13870 13879
imp 13880 92
imp 13881 92
imp 13846 13882
imp 13883 92
imp 13884 92
all 13885
imp 13886 92
imp 13887 92
all 13888
imp 13889 92
imp 13890 92
all 13891
imp 13892 92
imp 13893 92
all 13894
imp 13895 92
imp 6715 13896
imp 13897 92
imp 13845 13898
imp 13899 92
imp 1719 1971
imp 1969 13901
imp 1932 13902
imp 1895 13903
imp 13900 13904
all 13905
all 13906
all 13907
+ 1942 0
= 13909 1820
imp 13910 92
all 13911
imp 13912 92
imp 13913 1887
= 6757 1896
= 1622 6954
imp 13916 92
all 13917
imp 13918 92
+ 6959 733
= 20 13920
imp 13921 92
all 13922
imp 13923 92
imp 13924 92
imp 13919 13925
imp 13926 92
imp 13927 92
imp 6951 13928
imp 13929 92
imp 13930 92
imp 823 13931
imp 13932 92
imp 13933 92
all 13934
imp 13935 92
imp 13936 92
all 13937
imp 13938 92
imp 6830 1975
imp 13940 92
imp 13941 92
imp 13939 13942
imp 13943 92
imp 13944 92
imp 13915 13945
imp 13946 92
imp 13947 92
all 13948
imp 13949 92
imp 13950 92
all 13951
imp 13952 92
imp 13953 92
all 13954
imp 13955 92
imp 13956 92
all 13957
imp 13958 92
imp 6872 13959
imp 13960 92
imp 13914 13961
imp 13962 92
imp 13104 2164
imp 13565 13964
imp 13541 13965
imp 13963 13966
all 13967
all 13968
all 13969
all 13970
+ 1905 0
= 13972 1056
imp 13973 92
all 13974
imp 13975 92
imp 13976 1887
= 1889 1904
imp 13978 92
all 13979
imp 13980 92
= 1894 6234
= 1622 7104
imp 13983 92
all 13984
imp 13985 92
+ 7109 733
= 20 13987
imp 13988 92
all 13989
imp 13990 92
imp 13991 92
imp 13986 13992
imp 13993 92
imp 13994 92
imp 7101 13995
imp 13996 92
imp 13997 92
imp 823 13998
imp 13999 92
imp 14000 92
all 14001
imp 14002 92
imp 14003 92
all 14004
imp 14005 92
imp 14006 1978
imp 14007 92
imp 14008 92
imp 13982 14009
imp 14010 92
imp 14011 92
all 14012
imp 14013 92
imp 14014 92
all 14015
imp 14016 92
imp 14017 92
all 14018
imp 14019 92
imp 14020 92
all 14021
imp 14022 92
imp 13981 14023
imp 14024 92
imp 13977 14025
imp 14026 92
= 1818 1941
imp 13658 2165
imp 14028 14029
imp 14027 14030
all 14031
all 14032
all 14033
all 14034
all 14035
spec 2174 1056 5550
spec 14036 733 14037
spec 13971 151 14038
spec 13908 136 14039
spec 13838 20 14040
spec 13745 8 14041
spec 13627 0 14042
mp 1999 14043 5550
mp 1819 14044 5550
mp 1855 14045 5550
mp 1879 14046 5550
mp 1719 14047 5550
refl 1880
law 14049
subst 13534 1880 20 14048 14050
subst 12426 1880 1 13532 14051
mp 630 13514 14052
intro 14053
refl 1
law 14055
subst 215 1 151 5550 14056
mp 1887 14054 14057
intro 14058
mp 13473 13483 14059
mp 6374 5550 14060
intro 14061
gen 14062
mp 13470 13471 14063
intro 14064
dne 14065
mp 920 5550 14066
intro 14067
gen 14068
mp 13467 13468 14069
intro 14070
dne 14071
mp 635 5550 14072
intro 14073
gen 14074
mp 13467 13468 14075
intro 14076
dne 14077
mp 456 5550 14078
intro 14079
gen 14080
mp 934 5550 14081
intro 14082
dne 14083
intro 14084
intro 14085
gen 14086
gen 14087
gen 14088
mp 5157 13454 14089
intro 14090
imp 431 4486
all 14092
spec 4824 0 5550
spec 4823 8 14094
imp 12751 92
= 5 20
imp 14097 92
all 14098
imp 14099 92
spec 13479 8 13480
spec 115 8 5550
mp 14100 14101 14102
= 1 136
spec 12583 136 12584
mp 920 14105 5550
refl 136
law 14107
subst 9606 136 1 5550 14108
mp 14104 14106 14109
intro 14110
= 640 0
* 20 1
mul0 20
law 14114
= 640 670
refl 72
law 14117
subst 14116 8 1 5550 14118
subst 14112 14113 1 14115 14119
= 0 640
subst 14121 72 136 5550 14118
subst 10324 72 1 14120 14122
mp 4638 14111 14123
intro 14124
subst 215 1 8 5550 14056
mp 502 14125 14126
intro 14127
mp 14096 14103 14128
mp 456 14095 14129
spec 6369 0 5550
mp 431 14131 5550
imp 5025 11461
imp 12411 14133
= 12415 20
imp 14135 92
all 14136
imp 14137 92
= 12415 8
imp 14139 92
all 14140
imp 14141 92
imp 414 14142
imp 14138 14143
all 14144
spec 4462 11464 5550
spec 14145 20 14146
spec 14134 151 14147
mp 5250 14148 5550
= 4726 640
= 670 758
imp 14151 92
spec 14152 136 5550
subst 12668 640 4726 12296 12670
mp 14150 14153 14154
intro 14155
subst 5025 640 151 5550 14156
mp 4698 14149 14157
mp 5038 14132 14158
intro 14159
intro 14160
gen 14161
mp 5253 14130 14162
imp 13040 502
imp 13104 2264
imp 14165 92
imp 14166 92
imp 13080 14167
imp 14168 92
imp 14169 92
imp 13046 14170
imp 14171 92
imp 14172 92
all 14173
imp 14174 92
imp 14175 92
all 14176
imp 14177 92
imp 14178 92
all 14179
imp 14180 92
imp 14181 92
all 14182
imp 14183 92
imp 13045 14184
imp 14185 92
imp 14164 14186
imp 14187 92
imp 13179 414
= 1882 8
imp 14190 92
all 14191
imp 14192 92
= 7717 20
imp 14194 92
all 14195
imp 14196 92
+ 1208 8
= 28 14198
imp 14199 92
all 14200
imp 14201 92
+ 5432 0
= 14203 1241
imp 14204 92
all 14205
imp 14206 92
imp 14207 215
= 6426 5431
imp 14209 92
all 14210
imp 14211 92
= 6153 10274
+ 6432 1598
= 193 14214
imp 14215 92
all 14216
imp 14217 92
imp 14218 1618
all 14219
all 14220
* 10981 8
s 14222
= 1622 14223
imp 14224 92
all 14225
imp 14226 92
* 0 14223
+ 14228 733
= 20 14229
imp 14230 92
all 14231
imp 14232 92
imp 14233 92
imp 14227 14234
imp 14235 92
imp 14236 92
imp 14221 14237
imp 14238 92
imp 14239 92
imp 823 14240
imp 14241 92
imp 14242 92
all 14243
imp 14244 92
imp 14245 92
all 14246
imp 14247 92
imp 14248 6507
imp 14249 92
imp 14250 92
imp 14213 14251
imp 14252 92
imp 14253 92
all 14254
imp 14255 92
imp 14256 92
all 14257
imp 14258 92
imp 14259 92
all 14260
imp 14261 92
imp 14262 92
all 14263
imp 14264 92
imp 14212 14265
imp 14266 92
imp 14208 14267
imp 14268 92
imp 14269 4458
all 14270
imp 14202 14271
imp 351 14272
imp 14197 14273
imp 586 14274
spec 5033 0 5550
spec 5032 1056 14276
spec 14275 733 14277
mp 431 14278 5550
imp 5058 92
spec 353 0 5550
spec 352 1056 14281
spec 13034 0 5550
mp 431 14283 5550
mp 5060 5550 5550
intro 14285
intro 14286
mp 5062 14284 14287
intro 14288
dne 14289
mp 5058 14290 5550
= 11457 1056
imp 14292 92
all 14293
imp 14294 92
= 12415 1063
imp 14296 92
all 14297
imp 14298 92
* 535 62
= 14300 1056
spec 14297 62 5550
* 3707 72
= 14303 0
* 72 73
* 640 172
= 14306 0
* 733 73
* 1056 172
= 14309 0
= 14309 7703
refl 14308
law 14312
subst 14311 73 151 5550 14313
subst 14310 12626 1056 5550 14314
* 0 172
= 14306 14316
refl 14305
law 14318
subst 14317 72 733 5550 14319
subst 14307 14308 1056 14315 14320
* 0 12790
= 0 14306
* 12792 13524
* 4726 3362
= 14325 0
* 0 535
* 8 14327
* 20 12677
= 14329 0
* 67 535
* 12792 0
* 8 73
= 14332 14333
spec 88 8 10574
spec 14334 535 14335
* 62 535
* 72 3707
= 14338 12523
refl 14337
law 14340
subst 14339 62 67 13527 14341
= 0 14338
spec 12689 0 12690
spec 87 535 14344
subst 14343 14337 14328 14345 14341
subst 14330 14337 14331 14342 14346
subst 14330 14331 14322 14336 14347
* 20 13524
* 8 14349
* 20 12679
= 14351 73
= 12679 0
* 13524 20
* 3362 0
* 8 670
= 14355 14356
spec 88 20 10574
spec 14357 20 14358
* 73 20
= 12693 1475
spec 12804 0 12805
refl 14360
law 14363
subst 14361 73 13524 14362 14364
= 0 12693
spec 12647 0 12648
spec 12688 20 14367
subst 14366 14360 14349 14368 14364
subst 14353 14360 14354 14365 14369
subst 14353 14354 14327 14359 14370
refl 14350
law 14372
subst 14352 14349 14327 14371 14373
spec 12799 13524 12800
subst 14326 14350 14328 14374 14375
subst 14326 14328 14322 14348 14376
* 12792 73
* 4726 172
= 14379 12797
refl 14378
law 14381
subst 14380 73 13524 14362 14382
subst 14317 72 12792 12806 14319
subst 14307 14378 14324 14383 14384
subst 14307 14324 14322 14377 14385
subst 14323 14305 14322 14386 14319
* 535 67
* 3707 12792
= 14389 0
* 0 12792
* 20 14391
* 8 4726
* 136 14393
= 14394 0
* 0 12793
* 8 12794
= 14397 62
refl 14396
law 14399
subst 14398 12793 12790 12817 14400
* 13524 12792
spec 14357 12792 14358
* 73 12792
* 172 4726
* 0 4726
= 14405 14406
refl 14404
law 14408
subst 14407 73 13524 14362 14409
= 0 14405
spec 12688 12792 14367
subst 14411 14404 14392 14412 14409
subst 14395 14404 14402 14410 14413
subst 14395 14402 14396 14403 14414
subst 14395 14396 14322 14401 14415
* 20 67
* 20 14417
* 136 12792
* 136 14419
= 14420 670
= 14419 0
* 0 72
* 8 640
= 14424 62
refl 14423
law 14426
subst 14425 72 12792 12806 14427
* 13524 8
spec 14357 8 14358
* 73 8
* 172 20
= 14432 13524
refl 14431
law 14434
subst 14433 73 13524 14362 14435
= 0 14432
spec 12688 8 14367
subst 14437 14431 14417 14438 14435
subst 14422 14431 14429 14436 14439
subst 14422 14429 14423 14430 14440
subst 14422 14423 14391 14428 14441
refl 14418
law 14443
subst 14421 14417 14391 14442 14444
spec 12824 67 12825
subst 14390 14418 14392 14445 14446
subst 14390 14392 14322 14416 14447
= 14303 12415
refl 14300
law 14450
subst 14449 62 67 13527 14451
subst 14304 14388 14322 14448 14452
subst 14304 14322 14305 14387 14453
subst 14304 14305 1056 14321 14454
mp 14301 14302 14455
intro 14456
mp 14299 5550 14457
intro 14458
gen 14459
mp 12161 5550 14460
intro 14461
dne 14462
mp 14295 5550 14463
intro 14464
gen 14465
mp 1040 14291 14466
intro 14467
dne 14468
mp 5038 14132 14469
intro 14470
mp 14280 14282 14471
mp 14193 14279 14472
= 2910 1658
imp 14474 92
all 14475
imp 14476 92
= 1882 1623
imp 14478 92
all 14479
imp 14480 92
= 7717 8
imp 14482 92
all 14483
imp 14484 92
imp 14485 14193
imp 14481 14486
imp 132 14485
imp 14197 14488
all 14489
spec 149 734 5550
spec 14490 1307 14491
spec 14487 0 14492
= 1882 9
imp 14494 92
all 14495
imp 14496 92
imp 10468 14497
spec 199 733 5550
spec 14498 1056 14499
mp 1893 14500 5550
mp 14477 14493 14501
mp 14193 14502 14472
mp 10454 14473 14503
spec 13023 0 5550
mp 431 14505 5550
mp 5048 5550 5550
intro 14507
intro 14508
mp 5051 14506 14509
intro 14510
dne 14511
imp 5025 414
imp 12162 14513
spec 4461 20 11465
spec 14514 151 14515
mp 575 14516 5550
mp 4698 14517 14157
mp 928 14512 14518
mp 5047 14504 14519
spec 14189 8 14520
mp 14188 14521 5550
intro 14522
intro 14523
gen 14524
mp 14093 14163 14525
= 4536 170
imp 14527 92
all 14528
imp 14529 92
spec 14528 0 5550
= 4534 0
* 758 8
= 14533 0
* 151 172
= 14535 4568
refl 12811
law 14537
subst 14536 73 8 5550 14538
= 0 14535
= 14535 0
* 136 13524
* 151 3362
= 14543 0
* 0 640
* 8 758
= 14546 62
refl 14545
law 14548
subst 14547 640 4726 12296 14549
* 1475 20
spec 12532 20 12533
* 670 20
* 768 136
= 14554 1475
refl 14553
law 14556
subst 14555 670 1475 12538 14557
= 0 14554
spec 12545 20 12551
subst 14559 14553 14542 14560 14557
subst 14544 14553 14551 14558 14561
subst 14544 14551 14545 14552 14562
subst 14544 14545 14406 14550 14563
subst 14536 73 13524 14362 14538
subst 14541 14542 14406 14564 14565
subst 14540 12811 14406 14566 14538
* 12237 8
= 14568 0
* 20 1475
* 136 12526
= 14571 0
* 13524 136
spec 14357 136 14358
* 73 136
* 172 151
= 14576 10521
refl 14575
law 14578
subst 14577 73 13524 14362 14579
= 0 14576
spec 12688 136 14367
subst 14581 14575 14570 14582 14579
subst 14572 14575 14573 14580 14583
subst 14572 14573 14406 14574 14584
* 136 768
= 14586 670
refl 12798
law 14588
subst 14587 670 1475 12538 14589
spec 12658 0 12659
subst 14569 12798 14570 14590 14591
subst 14569 14570 14406 14585 14592
= 14533 67
refl 4680
law 14595
subst 14594 640 4726 12296 14596
subst 14534 12797 14406 14593 14597
subst 14534 14406 12811 14567 14598
subst 14534 12811 172 14539 14599
= 4534 67
subst 12668 640 151 5550 12670
refl 4568
law 14603
subst 14601 151 640 14602 14604
subst 14532 4680 172 14600 14605
mp 5136 14531 14606
intro 14607
mp 14530 5550 14608
intro 14609
gen 14610
mp 413 14526 14611
intro 14612
dne 14613
intro 14614
intro 14615
intro 14616
intro 14617
intro 14618
intro 14619
intro 14620
gen 14621
gen 14622
gen 14623
gen 14624
gen 14625
gen 14626
mp 5152 14091 14627
intro 14628
= 21 21
= 152 4364
imp 14631 92
all 14632
imp 14633 92
= 2916 1596
imp 14635 92
all 14636
imp 14637 92
= 4364 4364
+ 4348 0
= 14640 151
imp 14641 92
all 14642
imp 14643 92
imp 14644 215
= 152 1596
imp 14646 92
all 14647
imp 14648 92
= 2187 5043
= 193 5086
imp 14651 92
all 14652
imp 14653 92
imp 14654 1618
all 14655
all 14656
* 6584 8
s 14658
= 1622 14659
imp 14660 92
all 14661
imp 14662 92
* 0 14659
+ 14664 733
= 20 14665
imp 14666 92
all 14667
imp 14668 92
imp 14669 92
imp 14663 14670
imp 14671 92
imp 14672 92
imp 14657 14673
imp 14674 92
imp 14675 92
imp 823 14676
imp 14677 92
imp 14678 92
all 14679
imp 14680 92
imp 14681 92
all 14682
imp 14683 92
imp 14684 2824
imp 14685 92
imp 14686 92
imp 14650 14687
imp 14688 92
imp 14689 92
all 14690
imp 14691 92
imp 14692 92
all 14693
imp 14694 92
imp 14695 92
all 14696
imp 14697 92
imp 14698 92
all 14699
imp 14700 92
imp 14649 14701
imp 14702 92
imp 14645 14703
imp 14704 92
imp 14705 4937
imp 14639 14706
imp 14638 14707
imp 757 14708
imp 2297 14709
imp 4901 14710
= 0 1056
imp 326 14712
imp 6339 14713
all 14714
imp 14715 92
imp 9129 14716
imp 14717 92
= 1622 1056
imp 14719 92
all 14720
imp 14721 92
= 1596 8
imp 1055 215
= 2921 733
imp 1650 2973
imp 14726 92
imp 14727 92
imp 14725 14728
imp 14729 92
imp 14730 92
all 14731
imp 14732 92
imp 14733 92
all 14734
imp 14735 92
imp 14736 92
all 14737
imp 14738 92
imp 14739 92
all 14740
imp 14741 92
imp 4905 14742
imp 14743 92
imp 14724 14744
imp 14745 92
= 7703 8
imp 14747 92
all 14748
imp 14749 92
imp 14746 14750
imp 14723 14751
imp 11930 14752
imp 11592 14753
imp 14722 14754
imp 14718 14755
all 14756
= 316 1063
imp 14758 92
all 14759
imp 14760 92
= 0 1063
imp 326 14762
imp 6408 14763
all 14764
imp 14765 92
imp 14761 14766
imp 14767 92
= 2910 1063
imp 14769 92
all 14770
imp 14771 92
= 4269 8
imp 1201 215
= 1894 733
imp 1650 2867
imp 14776 92
imp 14777 92
imp 14775 14778
imp 14779 92
imp 14780 92
all 14781
imp 14782 92
imp 14783 92
all 14784
imp 14785 92
imp 14786 92
all 14787
imp 14788 92
imp 14789 92
all 14790
imp 14791 92
imp 11930 14792
imp 14793 92
imp 14774 14794
imp 14795 92
= 7830 8
imp 14797 92
all 14798
imp 14799 92
imp 14796 14800
imp 14773 14801
imp 10464 14802
imp 4403 14803
imp 14772 14804
imp 14768 14805
all 14806
all 14807
= 316 1208
imp 14809 92
all 14810
imp 14811 92
= 0 1208
imp 326 14813
imp 6572 14814
all 14815
imp 14816 92
imp 14812 14817
imp 14818 92
= 448 1208
imp 14820 92
all 14821
imp 14822 92
= 7925 8
imp 14824 92
all 14825
imp 14826 92
imp 4933 14827
imp 4906 14828
imp 13408 14829
imp 4301 14830
imp 14823 14831
imp 14819 14832
all 14833
all 14834
all 14835
spec 4947 136 5550
spec 14836 20 14837
spec 14808 8 14838
spec 14757 21 14839
spec 14711 0 14840
mp 9612 14841 5550
mp 2627 14842 5550
mp 4644 14843 5550
mp 14634 14844 5550
refl 21
law 14846
mp 14630 14845 14847
mp 5021 14848 5550
intro 14849
gen 14850
intro 14851
intro 14852
intro 14853
intro 14854
gen 14855
gen 14856
gen 14857
mp 5034 14629 14858
intro 14859
imp 2136 92
all 14861
spec 1816 8 5550
= 7703 20
imp 14864 92
all 14865
imp 14866 92
imp 13738 92
all 14868
spec 1816 151 5550
= 7830 136
imp 14871 92
all 14872
imp 14873 92
= 7925 151
imp 14875 92
all 14876
imp 14877 92
= 7925 768
imp 14879 92
all 14880
imp 14881 92
imp 14882 14878
imp 14878 14882
imp 14884 92
imp 14883 14885
imp 6572 4742
all 14887
= 62 6362
imp 14889 92
all 14890
imp 14891 92
imp 14892 928
imp 928 14892
imp 14894 92
imp 14893 14895
imp 14896 92
imp 4763 14897
* 1056 20
= 62 14899
imp 14900 92
all 14901
imp 14902 92
imp 14903 4706
imp 4706 14903
imp 14905 92
imp 14904 14906
imp 14907 92
imp 4763 14908
all 14909
spec 4775 136 5550
spec 14910 0 14911
spec 14898 1063 14912
= 8060 20
imp 14914 92
all 14915
imp 14916 92
= 1882 1063
imp 14918 92
all 14919
imp 14920 92
spec 205 1056 5550
= 6426 1063
imp 14923 92
all 14924
imp 14925 92
= 1882 1241
imp 14927 92
all 14928
imp 14929 92
= 7717 1598
imp 14931 92
all 14932
imp 14933 92
imp 8895 14485
imp 14934 14935
= 7840 20
imp 14937 92
all 14938
imp 14939 92
= 7840 8
imp 14941 92
all 14942
imp 14943 92
imp 132 14944
imp 14940 14945
all 14946
spec 149 1307 5550
spec 14947 1208 14948
spec 14936 1056 14949
mp 14930 14950 5550
= 10326 8
imp 14952 92
all 14953
imp 14954 92
= 6591 1208
imp 14956 92
all 14957
imp 14958 92
imp 14955 14959
imp 13507 14960
= 10431 8
imp 14962 92
all 14963
imp 14964 92
= 6752 20
imp 14966 92
all 14967
imp 14968 92
imp 14965 14969
imp 1780 14970
all 14971
= 316 1241
imp 14973 92
all 14974
imp 14975 92
= 62 1598
imp 14977 92
all 14978
imp 14979 92
= 0 1241
imp 326 14981
imp 14980 14982
all 14983
imp 14984 92
imp 14976 14985
imp 14986 92
spec 4839 1208 5550
mp 14987 14988 5550
spec 14972 1056 14989
spec 14961 8 14990
mp 2536 14991 5550
mp 14917 14992 5550
mp 14926 14951 14993
mp 14921 14922 14994
intro 14995
mp 14984 5550 5550
intro 14997
intro 14998
mp 14986 5550 14999
intro 15000
dne 15001
spec 14983 0 15002
mp 6572 15003 5550
mp 326 15004 5550
subst 575 0 1208 15005 5550
mp 14917 14996 15006
intro 15007
dne 15008
intro 15009
intro 15010
gen 15011
mp 14888 14913 15012
mp 14883 5550 5550
intro 15014
intro 15015
mp 14886 15013 15016
intro 15017
dne 15018
* 768 20
= 7925 15020
imp 15021 92
all 15022
imp 15023 92
imp 15024 14882
imp 14882 15024
imp 15026 92
imp 15025 15027
imp 6572 4761
all 15029
* 6362 136
= 62 15031
imp 15032 92
all 15033
imp 15034 92
imp 15035 14892
imp 14892 15035
imp 15037 92
imp 15036 15038
imp 15039 92
imp 4779 15040
* 6391 20
= 62 15042
imp 15043 92
all 15044
imp 15045 92
= 62 6391
imp 15047 92
all 15048
imp 15049 92
imp 15046 15050
imp 15050 15046
imp 15052 92
imp 15051 15053
imp 15054 92
imp 4763 15055
all 15056
spec 4775 670 5550
spec 15057 8 15058
spec 15041 1063 15059
= 8060 136
imp 15061 92
all 15062
imp 15063 92
= 7717 1208
imp 15065 92
all 15066
imp 15067 92
spec 205 1063 5550
= 6426 1208
imp 15070 92
all 15071
imp 15072 92
= 7717 1241
imp 15074 92
all 15075
imp 15076 92
= 7840 1598
imp 15078 92
all 15079
imp 15080 92
imp 8895 14944
imp 15081 15082
= 7940 20
imp 15084 92
all 15085
imp 15086 92
= 7940 8
imp 15088 92
all 15089
imp 15090 92
imp 132 15091
imp 15087 15092
all 15093
spec 149 1658 5550
spec 15094 1208 15095
spec 15083 1063 15096
mp 15077 15097 5550
= 545 2198
imp 15099 92
all 15100
imp 15101 92
+ 2203 136
= 20 15103
imp 15104 92
all 15105
imp 15106 92
imp 15107 92
imp 15102 15108
imp 15109 92
imp 15110 92
imp 2195 15111
imp 15112 92
imp 15113 92
imp 823 15114
imp 15115 92
imp 15116 92
all 15117
imp 15118 92
imp 15119 92
all 15120
imp 15121 92
= 6591 1241
imp 15123 92
all 15124
imp 15125 92
imp 14955 15126
imp 15122 15127
spec 14972 1063 14989
spec 15128 20 15129
mp 2512 15130 5550
mp 15064 15131 5550
mp 15073 15098 15132
mp 15068 15069 15133
intro 15134
subst 1041 0 1208 15005 5550
mp 15064 15135 15136
intro 15137
dne 15138
intro 15139
intro 15140
gen 15141
mp 15030 15060 15142
mp 15025 5550 5550
intro 15144
intro 15145
mp 15028 15143 15146
intro 15147
dne 15148
= 8060 8
imp 15150 92
all 15151
imp 15152 92
* 62 136
* 670 8
* 72 151
= 15156 0
* 0 3362
= 0 15020
= 15020 0
* 1475 8
* 12526 20
= 15162 0
* 8 170
= 15164 62
refl 14316
law 15166
subst 15165 172 3362 12695 15167
spec 12532 8 12533
subst 15163 14316 15158 15168 15169
= 15020 13524
refl 15155
law 15172
subst 15171 670 1475 12538 15173
subst 15160 15161 15158 15170 15174
subst 15159 15155 15158 15175 15173
* 67 136
spec 14334 136 14335
= 15156 10521
refl 15154
law 15180
subst 15179 62 67 13527 15181
subst 15157 15177 15158 15178 15182
subst 15157 15158 15155 15176 15183
= 0 15156
= 4963 151
imp 11629 4638
= 6375 733
imp 15188 92
all 15189
imp 15190 92
= 5412 1208
imp 13104 6311
imp 15193 92
imp 15194 92
imp 2223 15195
imp 15196 92
imp 15197 92
imp 15192 15198
imp 15199 92
imp 15200 92
all 15201
imp 15202 92
imp 15203 92
all 15204
imp 15205 92
imp 15206 92
all 15207
imp 15208 92
imp 15209 92
all 15210
imp 15211 92
imp 15191 15212
imp 15213 92
imp 15187 15214
imp 15215 92
imp 11987 1887
= 6228 1056
imp 15218 92
all 15219
imp 15220 92
= 6104 1241
imp 6305 1975
imp 15223 92
imp 15224 92
imp 2946 15225
imp 15226 92
imp 15227 92
imp 15222 15228
imp 15229 92
imp 15230 92
all 15231
imp 15232 92
imp 15233 92
all 15234
imp 15235 92
imp 15236 92
all 15237
imp 15238 92
imp 15239 92
all 15240
imp 15241 92
imp 15221 15242
imp 15243 92
imp 15217 15244
imp 15245 92
= 5043 733
= 2910 1625
imp 15248 92
all 15249
imp 15250 92
+ 1630 1056
= 20 15252
imp 15253 92
all 15254
imp 15255 92
imp 15256 92
imp 15251 15257
imp 15258 92
imp 15259 92
imp 1621 15260
imp 15261 92
imp 15262 92
imp 823 15263
imp 15264 92
imp 15265 92
all 15266
imp 15267 92
imp 15268 92
all 15269
imp 15270 92
* 73 151
= 15272 136
imp 13831 15273
imp 2512 15274
imp 15271 15275
imp 15247 15276
imp 15246 15277
imp 14930 13539
= 6153 1598
imp 6504 13571
imp 15281 92
imp 15282 92
imp 1932 15283
imp 15284 92
imp 15285 92
imp 15280 15286
imp 15287 92
imp 15288 92
all 15289
imp 15290 92
imp 15291 92
all 15292
imp 15293 92
imp 15294 92
all 15295
imp 15296 92
imp 15297 92
all 15298
imp 15299 92
imp 14926 15300
imp 15301 92
imp 15279 15302
imp 15303 92
= 3897 1056
= 1882 1830
imp 15306 92
all 15307
imp 15308 92
+ 1835 1063
= 20 15310
imp 15311 92
all 15312
imp 15313 92
imp 15314 92
imp 15309 15315
imp 15316 92
imp 15317 92
imp 1827 15318
imp 15319 92
imp 15320 92
imp 823 15321
imp 15322 92
imp 15323 92
all 15324
imp 15325 92
imp 15326 92
all 15327
imp 15328 92
= 2259 151
imp 13507 15330
imp 2970 15331
imp 15329 15332
imp 15305 15333
imp 15304 15334
all 15335
imp 14934 13632
= 6596 1820
imp 6669 13664
imp 15339 92
imp 15340 92
imp 13565 15341
imp 15342 92
imp 15343 92
imp 15338 15344
imp 15345 92
imp 15346 92
all 15347
imp 15348 92
imp 15349 92
all 15350
imp 15351 92
imp 15352 92
all 15353
imp 15354 92
imp 15355 92
all 15356
imp 15357 92
imp 14959 15358
imp 15359 92
imp 15337 15360
imp 15361 92
= 4972 1063
imp 15122 3103
imp 1969 15364
imp 2512 15365
imp 15363 15366
imp 15362 15367
all 15368
all 15369
= 7840 1820
imp 15371 92
all 15372
imp 15373 92
imp 15374 13750
= 6752 1241
imp 15376 92
all 15377
imp 15378 92
= 6757 1941
imp 6830 13782
imp 15381 92
imp 15382 92
imp 13658 15383
imp 15384 92
imp 15385 92
imp 15380 15386
imp 15387 92
imp 15388 92
all 15389
imp 15390 92
imp 15391 92
all 15392
imp 15393 92
imp 15394 92
all 15395
imp 15396 92
imp 15397 92
all 15398
imp 15399 92
imp 15379 15400
imp 15401 92
imp 15375 15402
imp 15403 92
imp 1719 6307
imp 13104 15405
imp 2223 15406
imp 15192 15407
imp 15404 15408
all 15409
all 15410
all 15411
= 7940 1941
imp 15413 92
all 15414
imp 15415 92
imp 15416 1887
= 6901 1598
imp 15418 92
all 15419
imp 15420 92
= 6906 1904
imp 6979 1975
imp 15423 92
imp 15424 92
imp 13776 15425
imp 15426 92
imp 15427 92
imp 15422 15428
imp 15429 92
imp 15430 92
all 15431
imp 15432 92
imp 15433 92
all 15434
imp 15435 92
imp 15436 92
all 15437
imp 15438 92
imp 15439 92
all 15440
imp 15441 92
imp 15421 15442
imp 15443 92
imp 15417 15444
imp 15445 92
imp 6305 2164
imp 2946 15447
imp 15222 15448
imp 15446 15449
all 15450
all 15451
all 15452
all 15453
= 13839 1056
imp 15455 92
all 15456
imp 15457 92
imp 15458 1887
= 1889 1820
imp 15460 92
all 15461
imp 15462 92
= 1894 1933
imp 13870 1978
imp 15465 92
imp 15466 92
imp 15464 15467
imp 15468 92
imp 15469 92
all 15470
imp 15471 92
imp 15472 92
all 15473
imp 15474 92
imp 15475 92
all 15476
imp 15477 92
imp 15478 92
all 15479
imp 15480 92
imp 15463 15481
imp 15482 92
imp 15459 15483
imp 15484 92
= 1818 1598
imp 1932 2165
imp 15486 15487
imp 15485 15488
all 15489
all 15490
all 15491
all 15492
all 15493
spec 2174 151 5550
spec 15494 1056 15495
spec 15454 136 15496
spec 15412 733 15497
spec 15370 20 15498
spec 15336 8 15499
spec 15278 0 15500
mp 15216 15501 5550
mp 15186 15502 5550
mp 2043 15503 5550
mp 2536 15504 5550
mp 13738 15505 5550
subst 15185 15154 20 15506 15181
imp 13738 15153
= 6228 733
imp 15509 92
all 15510
imp 15511 92
= 255 1241
imp 15513 92
all 15514
imp 15515 92
imp 1780 14955
all 15517
imp 8885 15518
imp 15516 15519
spec 4889 1063 5550
spec 15520 151 15521
spec 9034 1063 9039
mp 711 15523 12586
mp 14812 5550 5550
intro 15525
intro 15526
mp 14818 5550 15527
intro 15528
dne 15529
mp 14812 15524 15530
mp 6697 15522 15531
mp 15512 15532 5550
spec 15508 20 15533
mp 2043 15534 5550
subst 15153 20 15154 15507 15535
subst 15153 15154 15155 15184 15536
mp 15024 15149 15537
mp 14882 15019 15538
mp 14878 5550 15539
intro 15540
gen 15541
mp 14869 14870 15542
intro 15543
dne 15544
mp 14874 5550 15545
intro 15546
gen 15547
mp 14869 14870 15548
intro 15549
dne 15550
mp 14867 5550 15551
intro 15552
gen 15553
mp 14862 14863 15554
intro 15555
dne 15556
intro 15557
intro 15558
intro 15559
intro 15560
intro 15561
intro 15562
gen 15563
gen 15564
gen 15565
gen 15566
gen 15567
mp 4948 14860 15568
intro 15569
imp 414 4937
imp 12471 15571
imp 414 14750
imp 14867 15573
all 15574
spec 4462 136 5550
spec 15575 0 15576
spec 15572 8 15577
imp 13465 4937
imp 6374 15579
spec 4843 136 5550
spec 15580 0 15581
mp 920 15582 5550
mp 1719 15583 5550
mp 5025 15578 15584
imp 1719 414
imp 1685 15586
imp 13465 414
imp 1879 15588
all 15589
imp 2536 4878
all 15591
all 15592
imp 9749 15593
spec 4883 136 5550
spec 15594 20 15595
mp 156 15596 5550
spec 15590 0 15597
spec 15587 8 15598
mp 1719 15599 5550
mp 2158 15600 5550
mp 424 15585 15601
mp 9585 5550 15602
intro 15603
gen 15604
mp 13470 13471 15605
intro 15606
dne 15607
intro 15608
gen 15609
intro 15610
intro 15611
gen 15612
gen 15613
mp 4890 15570 15614
intro 15615
+ 1241 733
= 193 15617
imp 15618 92
all 15619
imp 15620 92
imp 15621 1618
all 15622
all 15623
s 2187
* 15625 8
s 15626
= 448 15627
imp 15628 92
all 15629
imp 15630 92
* 0 15627
+ 15632 151
= 20 15633
imp 15634 92
all 15635
imp 15636 92
imp 15637 92
imp 15631 15638
imp 15639 92
imp 15640 92
imp 15624 15641
imp 15642 92
imp 15643 92
imp 823 15644
imp 15645 92
imp 15646 92
all 15647
imp 15648 92
imp 15649 92
all 15650
imp 15651 92
+ 1598 1056
= 193 15653
imp 15654 92
all 15655
imp 15656 92
imp 15657 1618
all 15658
all 15659
+ 1208 151
s 15661
* 15662 8
s 15663
= 545 15664
imp 15665 92
all 15666
imp 15667 92
* 0 15664
+ 15669 136
= 20 15670
imp 15671 92
all 15672
imp 15673 92
imp 15674 92
imp 15668 15675
imp 15676 92
imp 15677 92
imp 15660 15678
imp 15679 92
imp 15680 92
imp 823 15681
imp 15682 92
imp 15683 92
all 15684
imp 15685 92
imp 15686 92
all 15687
imp 15688 92
imp 15689 5025
+ 1820 1056
= 193 15691
imp 15692 92
all 15693
imp 15694 92
imp 15695 1618
all 15696
all 15697
* 4410 8
s 15699
= 545 15700
imp 15701 92
all 15702
imp 15703 92
* 0 15700
+ 15705 136
= 20 15706
imp 15707 92
all 15708
imp 15709 92
imp 15710 92
imp 15704 15711
imp 15712 92
imp 15713 92
imp 15698 15714
imp 15715 92
imp 15716 92
imp 823 15717
imp 15718 92
imp 15719 92
all 15720
imp 15721 92
imp 15722 92
all 15723
imp 15724 92
imp 15725 4937
all 15726
= 193 13244
imp 15728 92
all 15729
imp 15730 92
imp 15731 1618
all 15732
all 15733
* 4308 8
s 15735
= 545 15736
imp 15737 92
all 15738
imp 15739 92
* 0 15736
+ 15741 136
= 20 15742
imp 15743 92
all 15744
imp 15745 92
imp 15746 92
imp 15740 15747
imp 15748 92
imp 15749 92
imp 15734 15750
imp 15751 92
imp 15752 92
imp 823 15753
imp 15754 92
imp 15755 92
all 15756
imp 15757 92
imp 15758 92
all 15759
imp 15760 92
imp 15761 4458
all 15762
all 15763
imp 13738 15764
spec 4876 151 5550
spec 15765 20 15766
mp 2043 15767 5550
spec 15727 0 15768
spec 15690 8 15769
imp 1055 1618
all 15771
all 15772
= 1622 3413
imp 15774 92
all 15775
imp 15776 92
+ 3418 733
= 20 15778
imp 15779 92
all 15780
imp 15781 92
imp 15782 92
imp 15777 15783
imp 15784 92
imp 15785 92
imp 15773 15786
imp 15787 92
imp 15788 92
imp 823 15789
imp 15790 92
imp 15791 92
all 15792
imp 15793 92
imp 15794 92
all 15795
imp 15796 92
= 0 1023
refl 152
law 15799
subst 15798 152 136 5550 15800
subst 15797 136 152 15801 5550
mp 15652 15770 15802
mp 875 5550 15803
intro 15804
gen 15805
mp 155 5550 15806
intro 15807
dne 15808
intro 15809
intro 15810
gen 15811
gen 15812
intro 15813
gen 15814
gen 15815
mp 4884 15616 15816
intro 15817
+ 1208 1307
= 193 15819
imp 15820 92
all 15821
imp 15822 92
imp 15823 1618
all 15824
all 15825
+ 1056 447
s 15827
* 15828 8
s 15829
= 545 15830
imp 15831 92
all 15832
imp 15833 92
* 0 15830
+ 15835 136
= 20 15836
imp 15837 92
all 15838
imp 15839 92
imp 15840 92
imp 15834 15841
imp 15842 92
imp 15843 92
imp 15826 15844
imp 15845 92
imp 15846 92
imp 823 15847
imp 15848 92
imp 15849 92
all 15850
imp 15851 92
imp 15852 92
all 15853
imp 15854 92
imp 15855 4458
all 15856
imp 4873 15857
all 15858
+ 1063 1
= 193 15860
imp 15861 92
all 15862
imp 15863 92
imp 15864 1618
all 15865
all 15866
* 11162 8
s 15868
= 545 15869
imp 15870 92
all 15871
imp 15872 92
* 0 15869
+ 15874 136
= 20 15875
imp 15876 92
all 15877
imp 15878 92
imp 15879 92
imp 15873 15880
imp 15881 92
imp 15882 92
imp 15867 15883
imp 15884 92
imp 15885 92
imp 823 15886
imp 15887 92
imp 15888 92
all 15889
imp 15890 92
imp 15891 92
all 15892
imp 15893 92
imp 15894 414
all 15895
ind 4873
imp 775 4458
spec 4740 8 5550
spec 15898 0 15899
= 1622 1694
imp 15901 92
all 15902
imp 15903 92
+ 1699 733
= 20 15905
imp 15906 92
all 15907
imp 15908 92
imp 15909 92
imp 15904 15910
imp 15911 92
imp 15912 92
imp 1692 15913
imp 15914 92
imp 15915 92
imp 823 15916
imp 15917 92
imp 15918 92
all 15919
imp 15920 92
imp 15921 92
all 15922
imp 15923 92
imp 1719 775
imp 15924 15925
imp 13465 128
imp 1685 15927
all 15928
spec 2162 20 5550
spec 15929 8 15930
spec 15926 0 15931
mp 2158 15932 5550
= 448 3413
imp 15934 92
all 15935
imp 15936 92
+ 3418 151
= 20 15938
imp 15939 92
all 15940
imp 15941 92
imp 15942 92
imp 15937 15943
imp 15944 92
imp 15945 92
imp 15773 15946
imp 15947 92
imp 15948 92
imp 823 15949
imp 15950 92
imp 15951 92
all 15952
imp 15953 92
imp 15954 92
all 15955
imp 15956 92
+ 20 1
add0 20
law 15959
subst 15957 15958 20 15960 5550
mp 2136 15933 15961
mp 128 15900 15962
intro 15963
gen 15964
mp 15896 15897 15965
+ 1241 1063
= 193 15967
imp 15968 92
all 15969
imp 15970 92
imp 15971 1618
all 15972
all 15973
s 13689
* 15975 8
s 15976
= 545 15977
imp 15978 92
all 15979
imp 15980 92
* 0 15977
+ 15982 136
= 20 15983
imp 15984 92
all 15985
imp 15986 92
imp 15987 92
imp 15981 15988
imp 15989 92
imp 15990 92
imp 15974 15991
imp 15992 92
imp 15993 92
imp 823 15994
imp 15995 92
imp 15996 92
all 15997
imp 15998 92
imp 15999 92
all 16000
imp 16001 92
s 157
* 16003 0
= 8 16004
imp 16005 92
imp 16002 16006
imp 16007 92
imp 16008 92
all 16009
s 1547
= 193 16011
imp 16012 92
all 16013
imp 16014 92
imp 16015 1618
all 16016
all 16017
s 1559
* 16019 8
s 16020
= 545 16021
imp 16022 92
all 16023
imp 16024 92
* 0 16021
+ 16026 136
= 20 16027
imp 16028 92
all 16029
imp 16030 92
imp 16031 92
imp 16025 16032
imp 16033 92
imp 16034 92
imp 16018 16035
imp 16036 92
imp 16037 92
imp 823 16038
imp 16039 92
imp 16040 92
all 16041
imp 16042 92
imp 16043 92
all 16044
imp 16045 92
s 15967
= 193 16047
imp 16048 92
all 16049
imp 16050 92
imp 16051 1618
all 16052
all 16053
s 15975
* 16055 8
s 16056
= 545 16057
imp 16058 92
all 16059
imp 16060 92
* 0 16057
+ 16062 136
= 20 16063
imp 16064 92
all 16065
imp 16066 92
imp 16067 92
imp 16061 16068
imp 16069 92
imp 16070 92
imp 16054 16071
imp 16072 92
imp 16073 92
imp 823 16074
imp 16075 92
imp 16076 92
all 16077
imp 16078 92
imp 16079 92
all 16080
imp 16081 92
+ 1598 1208
= 193 16083
imp 16084 92
all 16085
imp 16086 92
imp 16087 1618
all 16088
all 16089
* 16011 8
s 16091
= 545 16092
imp 16093 92
all 16094
imp 16095 92
* 0 16092
+ 16097 136
= 20 16098
imp 16099 92
all 16100
imp 16101 92
imp 16102 92
imp 16096 16103
imp 16104 92
imp 16105 92
imp 16090 16106
imp 16107 92
imp 16108 92
imp 823 16109
imp 16110 92
imp 16111 92
all 16112
imp 16113 92
imp 16114 92
all 16115
imp 16116 92
s 1818
* 16118 0
= 8 16119
imp 16120 92
imp 16117 16121
imp 16122 92
imp 16123 92
all 16124
imp 16125 92
imp 16082 16126
spec 2146 159 5550
spec 16127 0 16128
+ 136 9
s 159
+ 151 192
= 16132 0
+ 8 136
+ 54 16134
= 0 16003
= 16003 0
+ 16134 54
+ 20 151
+ 16139 54
= 16140 0
+ 8 12230
+ 20 255
+ 54 28
= 16143 16144
+ 136 11
+ 8 137
= 16146 16147
all 16148
spec 37 8 5550
spec 16149 54 16150
spec 16145 136 16151
+ 8 12258
+ 20 3546
= 16154 28
refl 16153
law 16156
subst 16155 12258 12230 12262 16157
+ 16139 0
+ 20 152
= 16159 16160
= 183 16146
all 16162
spec 26 8 5550
spec 16163 136 16164
spec 16161 54 16165
subst 16141 16153 16142 16158 16166
subst 16141 16142 16135 16152 16167
s 16134
= 0 16140
+ 16134 1
s 16171
+ 16139 1
s 16173
= 16174 217
add0 16134
law 16176
refl 16172
law 16178
subst 16175 16171 16134 16177 16179
addS 16134 1
law 16181
subst 16141 16172 16169 16180 16182
refl 16138
law 16184
subst 16170 16138 16169 16183 16185
= 16003 217
spec 12260 8 12261
refl 16131
law 16189
subst 16187 159 16134 16188 16190
subst 16137 16169 16138 16186 16191
subst 16137 16138 16135 16168 16192
subst 16136 16131 16135 16193 16190
+ 136 12310
+ 54 20
+ 151 16196
= 16197 0
+ 54 159
+ 54 157
= 16200 255
refl 16199
law 16202
subst 16201 159 16134 16188 16203
+ 151 255
+ 54 152
= 16205 16206
+ 733 11
+ 8 2916
= 16208 16209
all 16210
spec 37 136 5550
spec 16211 54 16212
spec 16207 8 16213
subst 16198 16199 16135 16204 16214
= 16132 152
= 192 0
+ 8 54
= 28 45
spec 18 8 5550
spec 16219 54 16220
+ 20 54
= 0 16222
= 16222 0
+ 8 1
s 16225
s 15958
= 16227 217
add0 8
law 16229
refl 16226
law 16231
subst 16228 16225 8 16230 16232
addS 8 1
law 16234
subst 16224 16226 9 16233 16235
refl 16218
law 16237
subst 16223 16218 9 16236 16238
subst 16217 16218 12310 16221 16239
refl 16130
law 16241
subst 16216 9 12310 16240 16242
subst 16133 16195 16135 16215 16243
subst 16133 16135 16131 16194 16244
subst 15957 16130 16131 16245 5550
mp 16046 16129 16246
subst 580 8 16004 5550 11713
* 0 16003
* 8 16118
= 16250 0
+ 13524 10521
+ 0 16252
* 16118 8
= 0 16254
= 16254 0
+ 54 16139
* 16257 0
+ 136 733
+ 54 16259
* 16260 8
= 16261 0
* 16139 0
+ 58 16263
* 16259 8
+ 809 16265
= 16266 0
+ 0 16263
+ 8 16265
= 16269 11
= 16265 0
+ 73 4568
+ 172 4534
= 16273 0
+ 13524 4568
+ 3362 4534
+ 3362 0
= 16276 16277
spec 12639 0 12640
refl 16275
law 16280
subst 16278 4568 10521 16279 16281
+ 0 4534
= 16273 16283
refl 16272
law 16285
subst 16284 73 13524 14362 16286
subst 16274 16275 16252 16282 16287
* 16259 0
+ 670 4536
= 16289 16290
+ 151 8
* 16292 0
+ 4568 62
= 16293 16294
all 16295
spec 83 20 5550
spec 16296 151 16297
spec 16291 0 16298
subst 16271 16272 16252 16288 16299
refl 16268
law 16301
subst 16270 16263 16252 16300 16302
+ 0 16265
= 16266 16304
spec 59 0 5550
refl 16264
law 16307
subst 16305 58 0 16306 16308
subst 16267 16268 16253 16303 16309
* 16260 0
+ 58 16289
= 16311 16312
spec 12314 16139 12315
spec 16313 0 16314
subst 16262 16264 16253 16310 16315
= 16254 67
= 16118 0
+ 16259 54
= 16319 0
+ 20 11128
+ 136 255
+ 54 137
= 16322 16323
+ 151 11
+ 8 152
= 16325 16326
all 16327
spec 37 20 5550
spec 16328 54 16329
spec 16324 151 16330
+ 136 11156
= 16332 137
refl 16154
law 16334
subst 16333 3546 11128 11155 16335
+ 16259 0
+ 136 2916
= 16337 16338
+ 16292 0
= 16340 16325
all 16341
spec 26 20 5550
spec 16342 151 16343
spec 16339 54 16344
subst 16320 16154 16321 16336 16345
subst 16320 16321 16257 16331 16346
s 16139
= 0 16319
+ 16259 1
s 16350
= 16351 217
add0 16139
law 16353
refl 16174
law 16355
subst 16352 16173 16139 16354 16356
addS 16139 1
law 16358
subst 16320 16174 16348 16357 16359
refl 16140
law 16361
subst 16349 16140 16348 16360 16362
= 16118 217
spec 11153 20 11154
refl 16003
law 16366
subst 16364 157 16139 16365 16367
subst 16318 16348 16140 16363 16368
subst 16318 16140 16257 16347 16369
refl 16004
law 16371
subst 16317 16003 16257 16370 16372
subst 16256 16258 16253 16316 16373
subst 16255 16004 16253 16374 16372
* 0 16257
* 8 16260
= 16377 0
* 0 16139
+ 55 16379
* 8 16259
+ 3394 16381
= 16382 0
+ 0 16379
+ 8 16381
= 16385 11
* 8 137
+ 3362 62
= 16387 16388
spec 76 20 10684
spec 16389 151 16390
refl 16384
law 16392
subst 16386 16379 16252 16391 16393
+ 0 16381
= 16382 16395
refl 16380
law 16397
subst 16396 55 0 10692 16398
subst 16383 16384 16253 16394 16399
spec 10699 16139 10700
subst 16378 16380 16253 16400 16401
= 16250 62
refl 16249
law 16404
subst 16403 16003 16257 16370 16405
subst 16251 16376 16253 16402 16406
subst 16251 16253 16004 16375 16407
imp 12471 12467
= 7703 72
imp 16410 92
all 16411
imp 16412 92
imp 14867 16413
all 16414
spec 882 136 5550
spec 16415 0 16416
spec 16409 16003 16417
imp 16117 4937
spec 16419 0 5550
mp 16002 16420 5550
mp 5025 16418 16421
subst 4937 16249 16004 16408 16422
subst 4937 16004 8 16248 16423
intro 16424
mp 16005 5550 5550
intro 16426
intro 16427
mp 16007 5550 16428
intro 16429
dne 16430
mp 16005 16425 16431
intro 16432
mp 16002 5550 5550
intro 16434
intro 16435
mp 16007 5550 16436
intro 16437
dne 16438
mp 16002 16433 16439
intro 16440
mp 16008 16441 5550
mp 9585 5550 16442
intro 16443
gen 16444
mp 16010 16247 16445
intro 16446
dne 16447
intro 16448
gen 16449
intro 16450
gen 16451
mp 15859 15966 16452
intro 16453
gen 16454
gen 16455
mp 4877 15818 16456
intro 16457
spec 610 8 5550
mp 456 16459 5550
= 20 61
imp 16461 92
imp 1780 16462
imp 16463 92
imp 16464 92
all 16465
= 193 734
imp 16467 92
all 16468
imp 16469 92
imp 16470 1618
all 16471
all 16472
* 392 8
s 16474
= 448 16475
imp 16476 92
all 16477
imp 16478 92
* 0 16475
+ 16480 151
= 20 16481
imp 16482 92
all 16483
imp 16484 92
imp 16485 92
imp 16479 16486
imp 16487 92
imp 16488 92
imp 16473 16489
imp 16490 92
imp 16491 92
imp 823 16492
imp 16493 92
imp 16494 92
all 16495
imp 16496 92
imp 16497 92
all 16498
imp 16499 92
spec 2146 0 5550
spec 2145 8 16501
subst 15797 20 217 5550 5550
mp 16500 16502 16503
spec 4591 0 5550
= 768 0
subst 668 20 61 5550 10336
= 768 67
refl 670
law 16509
subst 16508 136 9 5550 16510
subst 16506 61 20 16507 16511
mp 872 16505 16512
intro 16513
intro 16514
mp 16461 5550 5550
intro 16516
intro 16517
mp 16463 5550 16518
intro 16519
dne 16520
mp 16461 16515 16521
intro 16522
mp 1780 5550 5550
intro 16524
intro 16525
mp 16463 5550 16526
intro 16527
dne 16528
mp 1780 16523 16529
intro 16530
mp 16464 16531 5550
mp 4593 5550 16532
intro 16533
gen 16534
mp 16466 16504 16535
intro 16536
dne 16537
mp 875 5550 16538
intro 16539
gen 16540
mp 12749 16460 16541
intro 16542
dne 16543
intro 16544
intro 16545
gen 16546
gen 16547
mp 4844 16458 16548
intro 16549
imp 2122 9375
all 16551
imp 4837 16552
all 16553
imp 2109 9401
all 16555
ind 4837
spec 2110 0 5550
mp 2109 16558 5550
subst 4458 0 54 16559 5550
mp 9413 9415 16560
intro 16561
dne 16562
intro 16563
intro 16564
gen 16565
mp 16556 16557 16566
imp 3331 1618
all 16568
all 16569
imp 16570 3350
imp 16571 92
imp 16572 92
imp 823 16573
imp 16574 92
imp 16575 92
all 16576
imp 16577 92
imp 16578 92
all 16579
imp 16580 92
= 8 266
imp 16582 92
imp 1719 16583
imp 16584 92
imp 16585 92
all 16586
imp 16587 92
imp 16581 16588
spec 2146 8 5550
spec 16589 0 16590
mp 2122 16591 5550
= 4568 261
imp 16593 92
all 16594
imp 16595 92
imp 16596 92
imp 1154 9749
imp 3161 16598
spec 11933 20 11934
spec 16599 192 16600
imp 1719 9732
spec 16602 0 5550
mp 2136 16603 5550
= 4568 3092
imp 16605 92
all 16606
imp 16607 92
imp 16608 5025
imp 5025 16608
imp 16610 92
imp 16609 16611
imp 4210 325
imp 928 16613
all 16614
imp 5278 325
imp 424 16616
all 16617
* 447 20
= 62 16619
imp 16620 92
all 16621
imp 16622 92
imp 16623 424
imp 424 16623
imp 16625 92
imp 16624 16626
imp 16627 92
imp 16618 16628
imp 5952 325
imp 424 16630
all 16631
* 734 20
= 62 16633
imp 16634 92
all 16635
imp 16636 92
imp 16637 424
imp 424 16637
imp 16639 92
imp 16638 16640
imp 16641 92
imp 16632 16642
all 16643
spec 4787 192 5550
spec 16644 0 16645
spec 16629 136 16646
= 4536 447
imp 16648 92
all 16649
imp 16650 92
mp 4898 5550 5550
intro 16652
intro 16653
mp 4900 5550 16654
intro 16655
dne 16656
spec 4897 0 16657
mp 928 16658 5550
mp 326 16659 5550
subst 5278 0 151 16660 5550
mp 16651 5550 16661
intro 16662
dne 16663
intro 16664
intro 16665
gen 16666
mp 16615 16647 16667
mp 16609 5550 5550
intro 16669
intro 16670
mp 16612 16668 16671
intro 16672
dne 16673
subst 4937 8 2137 5550 5550
mp 16608 16674 16675
mp 5025 16604 16676
mp 156 16601 16677
mp 5540 16678 9756
mp 9589 5550 16679
intro 16680
= 192 1
imp 16682 92
spec 13010 192 13011
mp 16596 16684 5550
nz 20
law 16686
mp 16683 16685 16687
mp 9589 5550 16688
intro 16689
mp 16597 16681 16690
intro 16691
dne 16692
intro 16693
mp 2138 5550 5550
intro 16695
intro 16696
mp 2140 5550 16697
intro 16698
dne 16699
mp 2138 16694 16700
intro 16701
mp 2136 5550 5550
intro 16703
intro 16704
mp 2140 5550 16705
intro 16706
dne 16707
mp 2136 16702 16708
intro 16709
mp 2141 16710 5550
mp 9589 5550 16711
intro 16712
gen 16713
mp 2143 16592 16714
intro 16715
dne 16716
intro 16717
intro 16718
gen 16719
intro 16720
gen 16721
mp 16554 16567 16722
intro 16723
gen 16724
mp 4840 16550 16725
intro 16726
spec 12879 0 12880
mp 420 16728 11517
subst 425 0 54 5550 10059
mp 12877 16729 16730
intro 16731
spec 4830 0 5550
mp 324 16733 5550
mp 325 16732 16734
intro 16735
intro 16736
gen 16737
mp 4834 16727 16738
intro 16739
spec 4828 0 5550
spec 4827 54 16741
mp 324 16742 5550
spec 100 0 5550
mp 100 16743 16744
intro 16745
gen 16746
mp 4831 16740 16747
intro 16748
imp 887 775
imp 145 16750
spec 238 8 5550
spec 16751 0 16752
imp 216 145
imp 4458 16754
spec 521 8 5550
spec 16755 0 16756
mp 414 16757 5550
mp 216 16758 5550
mp 132 16753 16759
spec 521 0 5550
spec 520 8 16761
mp 424 16762 5550
mp 503 16763 5550
mp 228 16760 16764
mp 128 5550 16765
intro 16766
subst 128 1 8 12757 5550
intro 16768
= 51 20
imp 16770 92
all 16771
imp 16772 92
spec 500 8 5550
subst 575 0 1 5550 5550
mp 16773 16774 16775
mp 502 16769 16776
subst 425 0 8 16777 10059
mp 128 5550 16778
intro 16779
mp 216 16767 16780
intro 16781
dne 16782
mp 128 5550 16783
intro 16784
subst 425 0 1 5550 10059
subst 775 1 0 16786 5550
intro 16787
spec 500 0 5550
subst 424 8 1 5550 5550
mp 499 16789 16790
mp 215 16788 16791
mp 128 5550 16792
intro 16793
mp 503 16785 16794
intro 16795
dne 16796
intro 16797
intro 16798
gen 16799
gen 16800
mp 4829 16749 16801
intro 16802
imp 424 1041
imp 431 16804
all 16805
imp 16806 575
imp 4817 16807
imp 511 16808
imp 351 16809
all 16810
all 16811
= 10 9
imp 16813 92
all 16814
imp 16815 92
= 10 192
imp 16817 92
all 16818
imp 16819 92
imp 16820 16809
imp 424 928
imp 431 16822
all 16823
imp 16824 1041
imp 4817 16825
imp 511 16826
imp 351 16827
all 16828
spec 16829 217 5550
spec 16821 0 16830
spec 110 217 5550
mp 16816 16831 16832
gen 16833
intro 16834
all 16821
imp 16811 16836
all 16837
imp 2015 4823
all 16839
ind 16811
spec 205 0 5550
imp 115 210
imp 827 16843
imp 132 5544
imp 2451 16845
all 16846
spec 149 217 5550
spec 16847 1 16848
spec 16844 0 16849
mp 2015 16850 5550
spec 115 0 5550
mp 115 16851 16852
mp 204 16842 16853
intro 16854
dne 16855
intro 16856
gen 16857
mp 16840 16841 16858
spec 4469 0 5550
mp 326 16860 5550
imp 424 4706
imp 431 16862
all 16863
imp 424 6339
imp 431 16865
all 16866
imp 16867 4706
imp 4817 16868
imp 511 16869
imp 639 16870
spec 16871 0 5550
= 10 640
imp 16873 92
all 16874
imp 16875 92
+ 4036 0
= 16877 172
imp 16878 92
all 16879
imp 16880 92
imp 132 16881
imp 456 16882
imp 4792 16883
= 16877 768
imp 16885 92
all 16886
imp 16887 92
imp 132 16888
imp 456 16889
imp 9107 16890
all 16891
all 16884
all 16893
spec 468 54 5550
spec 16894 8 16895
spec 16892 0 16896
spec 16884 0 16897
mp 441 16898 9523
spec 13479 0 13480
mp 115 16900 16852
mp 635 12585 5550
mp 12580 16902 12596
intro 16903
= 72 0
* 8 1
mul0 8
law 16907
= 72 73
refl 62
law 16910
subst 16909 0 1 5550 16911
subst 16905 16906 1 16908 16912
= 0 72
subst 16914 62 20 5550 16911
subst 12426 62 1 16913 16915
mp 630 16904 16916
intro 16917
subst 215 1 0 5550 14056
mp 215 16918 16919
intro 16920
mp 12582 16901 16921
mp 511 16899 16922
spec 110 0 5550
mp 110 16923 16924
subst 16876 58 0 16306 16925
subst 210 62 20 5550 16926
mp 615 16872 16927
mp 511 16928 16922
spec 5040 0 5550
mp 431 16930 5550
= 11457 136
imp 16932 92
all 16933
imp 16934 92
imp 4458 11461
imp 16935 16936
spec 14145 8 14146
spec 16937 136 16938
mp 4814 16939 5550
= 12792 72
= 73 640
imp 16942 92
spec 16943 20 5550
subst 14121 72 12792 12806 14118
mp 16941 16944 16945
intro 16946
subst 4458 72 136 5550 16947
mp 12162 16940 16948
mp 12359 16931 16949
intro 16950
intro 16951
gen 16952
mp 4817 16929 16953
imp 928 6339
imp 431 16955
spec 16956 0 5550
mp 431 16957 5550
= 73 136
imp 16959 92
all 16960
imp 16961 92
imp 4458 414
imp 16962 16963
spec 4461 8 11465
spec 16964 136 16965
mp 424 16966 5550
mp 12162 16967 16948
mp 1041 16958 16968
intro 16969
intro 16970
gen 16971
mp 16864 16954 16972
= 4568 1056
imp 16974 92
all 16975
imp 16976 92
imp 4458 92
= 12415 151
imp 16979 92
all 16980
imp 16981 92
spec 5040 20 5550
mp 4798 16983 5550
= 12507 733
imp 16985 92
all 16986
imp 16987 92
spec 16986 0 5550
subst 12517 640 151 5550 12521
subst 12514 12515 151 16990 12565
mp 16979 16989 16991
intro 16992
mp 16988 5550 16993
intro 16994
gen 16995
mp 874 5550 16996
intro 16997
dne 16998
mp 16982 16984 16999
intro 17000
= 670 12792
imp 17002 92
all 17003
imp 17004 92
imp 16978 875
imp 17005 17006
imp 17006 17005
imp 17008 92
imp 17007 17009
= 4568 72
imp 17011 92
all 17012
imp 17013 92
imp 9585 92
imp 17015 5025
imp 17014 17016
imp 17016 17014
imp 17018 92
imp 17017 17019
imp 17020 92
imp 9612 17021
spec 12480 0 12481
spec 17022 8 17023
mp 4798 17024 5550
mp 17007 5550 5550
intro 17026
intro 17027
mp 17010 17025 17028
intro 17029
dne 17030
= 1056 0
subst 16914 62 733 5550 16911
subst 17032 62 67 13527 17033
spec 16956 20 5550
mp 4798 17035 5550
mp 4702 17036 5550
subst 5025 733 67 17034 17037
mp 17005 17031 17038
mp 16978 17039 5550
mp 875 17001 17040
intro 17041
dne 17042
mp 4458 5550 17043
intro 17044
mp 4458 5550 5550
intro 17046
mp 16978 17045 17047
intro 17048
dne 17049
= 4536 1063
imp 17051 92
all 17052
imp 17053 92
spec 17052 0 5550
= 14586 0
subst 14587 670 8 5550 14589
subst 17056 72 1056 5550 17057
= 0 14586
subst 17056 14570 14406 14585 14590
subst 17059 12798 14406 17060 14589
subst 14534 14406 12798 17061 14598
subst 14534 12798 1056 17058 17062
subst 14532 4680 1056 17063 14605
mp 16974 17055 17064
intro 17065
mp 17054 5550 17066
intro 17067
gen 17068
mp 4457 17050 17069
intro 17070
dne 17071
mp 16977 5550 17072
intro 17073
gen 17074
mp 927 16973 17075
intro 17076
dne 17077
mp 4698 5550 17078
intro 17079
gen 17080
mp 423 5550 17081
intro 17082
dne 17083
intro 17084
mp 424 5550 5550
intro 17086
intro 17087
mp 4464 5550 17088
intro 17089
dne 17090
mp 424 17085 17091
intro 17092
mp 431 5550 5550
intro 17094
intro 17095
mp 4464 5550 17096
intro 17097
dne 17098
mp 431 17093 17099
intro 17100
mp 4465 17101 5550
mp 12162 5550 17102
intro 17103
gen 17104
mp 4467 16861 17105
intro 17106
dne 17107
mp 575 5550 17108
intro 17109
spec 100 20 5550
subst 1041 54 0 16730 17111
mp 575 5550 17112
intro 17113
mp 326 17110 17114
intro 17115
dne 17116
intro 17117
intro 17118
intro 17119
intro 17120
imp 16864 928
imp 4817 17122
imp 511 17123
imp 639 17124
spec 17125 0 5550
imp 145 210
imp 1258 17127
spec 16847 8 16848
spec 17128 20 17129
mp 351 17130 5550
= 545 9
imp 17132 92
all 17133
imp 17134 92
imp 17135 145
spec 608 8 5550
spec 17136 20 17137
mp 1105 17138 5550
mp 935 17131 17139
mp 615 17126 17140
intro 17141
gen 17142
mp 16829 17121 17143
intro 17144
gen 17145
intro 17146
gen 17147
mp 16838 16859 17148
mp 16812 16835 17149
gen 17150
mp 4825 16803 17151
intro 17152
imp 879 4458
imp 4458 879
imp 17155 92
imp 17154 17156
imp 1041 4761
all 17158
imp 928 325
imp 424 17160
all 17161
= 62 170
imp 17163 92
all 17164
imp 17165 92
imp 17166 424
imp 424 17166
imp 17168 92
imp 17167 17169
imp 17170 92
imp 17162 17171
all 17172
spec 4787 8 5550
spec 17173 0 17174
spec 4785 20 17175
mp 9609 5550 5550
intro 17177
intro 17178
mp 9611 5550 17179
intro 17180
dne 17181
spec 9608 0 17182
mp 1041 17183 5550
mp 326 17184 5550
subst 1041 0 136 17185 5550
mp 4593 5550 17186
intro 17187
dne 17188
intro 17189
intro 17190
gen 17191
mp 17159 17176 17192
mp 17154 5550 5550
intro 17194
intro 17195
mp 17157 17193 17196
intro 17197
dne 17198
mp 879 17199 5550
intro 17200
intro 17201
mp 4801 5550 17202
subst 16914 62 67 13527 16911
imp 9585 17014
all 16409
spec 882 20 5550
spec 17206 0 17207
spec 17205 8 17208
mp 4799 5550 5550
mp 4458 17209 17210
subst 5025 67 62 17204 17211
mp 879 5550 17212
intro 17213
imp 4593 5139
spec 17206 8 17207
spec 17215 0 17216
mp 875 17217 5550
mp 879 5550 17218
intro 17219
mp 4799 17214 17220
intro 17221
dne 17222
intro 17223
mp 4802 17203 17224
intro 17225
intro 17226
gen 17227
gen 17228
gen 17229
mp 4809 17153 17230
intro 17231
imp 4730 424
imp 424 4730
imp 17234 92
imp 17233 17235
= 62 12237
imp 17237 92
all 17238
imp 17239 92
imp 17240 575
imp 575 17240
imp 17242 92
imp 17241 17243
imp 17244 92
imp 17162 17245
imp 17166 1041
imp 1041 17166
imp 17248 92
imp 17247 17249
imp 17250 92
imp 4763 17251
all 17252
spec 4775 8 5550
spec 17253 20 17254
spec 17246 0 17255
mp 4779 17256 5550
mp 17233 5550 5550
intro 17258
intro 17259
mp 17236 17257 17260
intro 17261
dne 17262
subst 414 72 12792 12806 5550
mp 4730 17263 17264
intro 17265
mp 4780 5550 17266
= 73 172
imp 17268 92
all 17269
imp 17270 92
imp 16962 17271
spec 881 8 12207
spec 17272 20 17273
mp 424 17274 5550
subst 414 12792 72 16945 17275
intro 17276
mp 4781 17267 17277
intro 17278
intro 17279
gen 17280
gen 17281
gen 17282
mp 4788 17232 17283
intro 17284
= 62 172
imp 17286 92
all 17287
imp 17288 92
imp 575 324
imp 424 17290
all 17291
imp 17292 92
imp 4748 17293
imp 17294 92
imp 17295 92
imp 100 17296
imp 17297 92
= 58 136
imp 17299 92
all 17300
imp 17301 92
imp 1041 324
imp 575 17303
all 17304
imp 17305 92
imp 17302 17306
imp 17307 92
imp 17308 92
imp 4748 17309
imp 17310 92
= 62 758
imp 17312 92
all 17313
imp 17314 92
* 151 54
= 62 17316
imp 17317 92
all 17318
imp 17319 92
imp 17315 17320
imp 17166 17321
imp 17311 17322
= 58 151
imp 17324 92
all 17325
imp 17326 92
imp 928 324
imp 1041 17328
all 17329
imp 17330 92
imp 17327 17331
imp 17332 92
imp 17333 92
imp 17302 17334
imp 17335 92
= 62 12234
imp 17337 92
all 17338
imp 17339 92
imp 4725 17340
imp 4730 17341
imp 17336 17342
all 17343
imp 4706 1041
imp 928 17345
all 17346
imp 17347 92
imp 4698 17348
imp 17349 92
imp 17350 92
imp 4702 17351
imp 17352 92
imp 4720 4730
imp 4725 17354
imp 17353 17355
all 17356
all 17357
spec 4737 0 5550
spec 4736 8 17359
spec 17358 54 17360
spec 17344 20 17361
spec 17323 0 17362
spec 4759 0 5550
spec 4758 8 17364
mp 4763 17365 5550
mp 17298 17363 17366
= 13524 73
spec 17287 20 5550
subst 13432 73 13524 14362 13434
mp 17368 17369 17370
intro 17371
mp 17289 17367 17372
mp 4767 17373 5550
subst 414 12234 20 12241 17374
intro 17375
mp 4768 5550 17376
spec 12206 8 12208
mp 575 17378 5550
intro 17379
mp 4769 17377 17380
intro 17381
intro 17382
gen 17383
gen 17384
gen 17385
mp 4776 17285 17386
intro 17387
spec 100 8 5550
mp 4748 5550 17389
mp 100 5550 16744
spec 4740 0 5550
spec 4739 54 17392
spec 17158 0 5550
mp 575 17394 5550
mp 424 17395 5550
mp 325 17393 17396
intro 17397
intro 17398
gen 17399
mp 4751 17391 17400
intro 17401
mp 4754 17390 17402
intro 17403
intro 17404
gen 17405
gen 17406
mp 4760 17388 17407
intro 17408
gen 12891
gen 17410
mp 4741 17409 17411
intro 17412
* 136 1056
= 62 17414
imp 17415 92
all 17416
imp 17417 92
= 62 1315
imp 17419 92
all 17420
imp 17421 92
* 151 1063
= 62 17423
imp 17424 92
all 17425
imp 17426 92
* 151 1056
= 62 17428
imp 17429 92
all 17430
imp 17431 92
imp 17432 424
imp 17427 17433
all 17434
imp 17435 92
imp 17422 17436
imp 17437 92
imp 17438 92
imp 17418 17439
imp 17440 92
imp 17441 92
all 17442
* 733 1208
= 62 17444
imp 17445 92
all 17446
imp 17447 92
imp 17448 4486
all 17449
imp 17450 92
imp 424 17451
imp 17452 92
imp 17453 92
imp 17427 17454
imp 17455 92
imp 17456 92
all 17457
imp 17458 92
spec 4678 12526 5550
spec 17459 3362 17460
= 73 12237
imp 17462 92
all 17463
imp 17464 92
= 670 1315
imp 17466 92
all 17467
imp 17468 92
= 670 17414
imp 17470 92
all 17471
imp 17472 92
mp 17438 5550 5550
intro 17474
intro 17475
mp 17440 5550 17476
intro 17477
dne 17478
mp 17435 5550 5550
intro 17480
intro 17481
mp 17437 17479 17482
intro 17483
dne 17484
spec 17434 20 17485
= 4716 4716
spec 17471 733 5550
refl 4716
law 17489
mp 17487 17488 17490
intro 17491
mp 17473 17486 17492
= 4721 4721
spec 17467 151 5550
refl 4721
law 17496
mp 17494 17495 17497
intro 17498
mp 17469 17493 17499
* 151 733
= 670 17501
imp 17502 92
all 17503
imp 17504 92
= 73 17501
imp 17506 92
all 17507
imp 17508 92
imp 4458 5025
imp 4593 17510
all 15572
spec 4462 20 5550
spec 17512 8 17513
spec 17511 12237 17514
= 670 17428
imp 17516 92
all 17517
imp 17518 92
= 670 17423
imp 17520 92
all 17521
imp 17522 92
* 733 1063
= 62 17524
imp 17525 92
all 17526
imp 17527 92
imp 17528 575
imp 17448 17529
= 73 17428
imp 17531 92
all 17532
imp 17533 92
all 17530
imp 17535 92
imp 17534 17536
= 73 17423
imp 17538 92
all 17539
imp 17540 92
imp 17537 92
imp 17542 92
imp 17541 17543
mp 17542 5550 5550
intro 17545
intro 17546
mp 17544 5550 17547
intro 17548
dne 17549
mp 17535 5550 5550
intro 17551
intro 17552
mp 17537 17550 17553
intro 17554
dne 17555
spec 17530 20 17556
mp 17523 17557 5550
mp 17519 17558 5550
mp 875 17515 17559
* 733 1056
= 62 17561
imp 17562 92
all 17563
imp 17564 92
* 6362 0
= 17566 4534
imp 17567 92
all 17568
imp 17569 92
imp 414 17570
* 14899 0
* 1056 8
= 17572 17573
imp 17574 92
all 17575
imp 17576 92
imp 414 17577
all 17578
spec 4687 136 5550
spec 17579 0 17580
spec 17571 151 17581
imp 6339 4706
imp 6408 17583
= 4536 1056
imp 17585 92
all 17586
imp 17587 92
all 17584
imp 17589 92
imp 17588 17590
imp 17591 92
imp 17592 92
imp 17054 17593
mp 17592 5550 5550
intro 17595
intro 17596
mp 17594 5550 17597
intro 17598
dne 17599
mp 17589 5550 5550
intro 17601
intro 17602
mp 17591 17600 17603
intro 17604
dne 17605
spec 17584 0 17606
= 12543 17423
imp 17608 92
all 17609
imp 17610 92
imp 4638 92
imp 1887 92
imp 17570 414
imp 17613 17614
imp 13539 92
imp 17577 414
imp 17616 17617
all 17618
spec 4693 136 5550
spec 17619 0 17620
spec 17615 1056 17621
mp 17612 17622 5550
= 0 768
subst 17624 670 8 5550 16510
mp 17541 5550 5550
intro 17626
intro 17627
mp 17544 5550 17628
intro 17629
dne 17630
subst 17448 8 670 17625 17631
mp 17611 17623 17632
mp 6339 17607 17633
= 12543 17428
imp 17635 92
all 17636
imp 17637 92
spec 17615 733 17621
mp 17612 17639 5550
mp 17534 5550 5550
intro 17641
intro 17642
mp 17537 17550 17643
intro 17644
dne 17645
subst 17528 8 670 17625 17646
mp 17638 17640 17647
mp 4706 17634 17648
mp 928 17582 17649
subst 17565 670 8 5550 17650
mp 17509 17560 17651
mp 17505 5550 17652
intro 17653
gen 17654
mp 4457 17500 17655
intro 17656
dne 17657
mp 17465 5550 17658
intro 17659
gen 17660
mp 17443 17461 17661
intro 17662
dne 17663
mp 4730 5550 17664
intro 17665
= 0 4726
= 1475 1
spec 52 20 5550
subst 17668 1 8 12757 17669
refl 12792
law 17671
subst 17667 12792 1 17670 17672
spec 105 0 5550
subst 414 1 12792 17673 17674
mp 4730 5550 17675
intro 17676
mp 503 17666 17677
intro 17678
dne 17679
intro 17680
intro 17681
intro 17682
gen 17683
gen 17684
gen 17685
gen 17686
gen 17687
mp 4738 17413 17688
intro 17689
spec 873 0 5550
= 151 217
imp 17692 92
all 17693
spec 222 136 5550
mp 17612 17695 5550
= 172 20
= 12601 244
* 136 217
= 12604 17699
= 170 136
imp 17700 17701
spec 12613 20 12614
spec 17702 0 17703
= 12617 670
* 170 733
= 17706 0
* 12626 20
= 17708 0
spec 12639 20 12640
subst 17709 170 4721 17710 5550
* 8 12237
= 0 17708
* 17501 20
= 17714 0
* 151 4716
= 17716 0
* 3362 151
spec 12685 151 12691
= 17706 10622
refl 14576
law 17721
subst 17720 172 3362 12695 17722
= 0 17706
spec 12701 151 12702
subst 17724 14576 14571 17725 17722
subst 17717 14576 17718 17723 17726
subst 17717 17718 17712 17719 17727
* 151 6362
= 17729 4568
spec 12639 8 12640
refl 14586
law 17732
subst 17730 768 12526 17731 17733
* 17501 0
* 151 4536
= 17735 17736
spec 12549 151 12550
spec 17737 8 17738
subst 17715 14586 14571 17734 17739
subst 17715 14571 17712 17728 17740
= 17708 13524
refl 14533
law 17743
subst 17742 758 12237 12641 17744
subst 17709 14568 17712 17741 17745
subst 17713 14533 17712 17746 17744
subst 17707 17718 17712 17719 17723
subst 17707 17712 14533 17747 17748
subst 17707 14533 4721 17711 17749
subst 17705 151 217 5550 17750
mp 17698 17704 17751
mp 17697 5550 17752
intro 17753
gen 17754
mp 17694 17696 17755
intro 17756
dne 17757
mp 411 17691 17758
intro 17759
mp 875 5550 17760
intro 17761
gen 17762
mp 4683 5550 17763
intro 17764
dne 17765
intro 17766
intro 17767
gen 17768
gen 17769
gen 17770
mp 4694 17690 17771
intro 17772
* 758 0
= 17774 170
imp 17775 92
all 17776
imp 17777 92
spec 17776 0 5550
mp 4681 17779 14600
intro 17780
mp 17778 5550 17781
intro 17782
gen 17783
mp 413 5550 17784
intro 17785
dne 17786
intro 17787
gen 17788
gen 17789
gen 17790
mp 4688 17773 17791
intro 17792
imp 928 4486
all 17794
imp 17795 92
imp 424 17796
imp 17797 92
imp 17798 92
imp 1041 17799
imp 17800 92
imp 17801 92
all 17802
imp 17803 92
imp 5650 17804
imp 2768 4673
all 17806
spec 4676 8 5550
spec 17807 8 17808
spec 17805 0 17809
mp 11366 17810 12054
gen 17811
gen 17812
mp 4679 17793 17813
intro 17814
= 28 261
imp 17816 92
all 17817
imp 17818 92
imp 17819 4673
all 17820
all 17821
imp 4676 17822
all 17823
imp 9400 4673
all 17825
all 17826
ind 4676
imp 575 4476
all 17829
imp 17830 92
imp 95 17831
imp 17832 92
imp 17833 92
imp 424 17834
imp 17835 92
spec 4671 0 5550
= 73 20
imp 17838 92
all 17839
imp 17840 92
imp 575 575
imp 424 17842
all 17843
imp 17844 92
imp 17841 17845
imp 17846 92
imp 17847 92
imp 414 17848
imp 17849 92
spec 4474 8 5550
mp 9400 17851 5550
subst 580 8 1 17852 11713
spec 4484 0 5550
subst 17850 1 8 17853 17854
mp 17836 17837 17855
intro 17856
intro 17857
gen 17858
gen 17859
mp 17827 17828 17860
imp 630 425
= 671 20
imp 17863 92
all 17864
imp 17865 92
imp 17866 92
imp 615 17867
imp 17868 92
imp 635 17869
imp 17870 92
imp 17862 17871
imp 17872 92
imp 17873 92
all 17874
spec 704 0 5550
spec 703 8 17876
imp 4664 92
all 17878
imp 17879 92
imp 4619 92
all 17881
imp 9348 4673
= 28 1056
imp 17884 92
all 17885
imp 17886 92
imp 17887 4673
all 17888
spec 17889 0 5550
spec 17883 20 17890
imp 1154 210
imp 4644 17892
spec 16847 20 16848
spec 17893 261 17894
mp 17870 5550 5550
intro 17896
intro 17897
mp 17872 5550 17898
intro 17899
dne 17900
imp 12580 92
spec 13479 20 13480
spec 115 20 5550
mp 11428 17903 17904
subst 215 1 20 5550 14056
mp 630 5550 17906
intro 17907
mp 17902 17905 17908
mp 635 17901 17909
mp 615 5550 5550
intro 17911
intro 17912
mp 17868 17910 17913
intro 17914
dne 17915
mp 615 17895 17916
mp 3487 17917 5550
mp 12103 12105 17918
mp 924 17891 17919
imp 4706 4603
all 17921
imp 17922 92
imp 1041 17923
imp 17924 92
imp 17925 92
imp 928 17926
imp 17927 92
imp 17928 92
all 17929
imp 17930 92
spec 17929 0 5550
imp 1887 12421
+ 4536 136
= 17934 151
imp 17935 92
all 17936
imp 17937 92
imp 17938 92
imp 757 17939
imp 17940 92
imp 6374 17941
imp 17942 92
imp 17933 17943
imp 17944 92
imp 4706 424
imp 1041 17946
all 17947
imp 17948 92
imp 928 17949
imp 17950 92
imp 17951 92
imp 575 17952
imp 17953 92
imp 17954 17928
imp 17945 17955
= 8 151
imp 13539 17957
+ 7703 20
= 17959 733
imp 17960 92
all 17961
imp 17962 92
imp 17963 92
imp 1201 17964
imp 17965 92
imp 6220 17966
imp 17967 92
imp 17958 17968
imp 17969 92
imp 6339 424
imp 575 17971
all 17972
imp 17973 92
imp 4706 17974
imp 17975 92
imp 17976 92
imp 424 17977
imp 17978 92
imp 6339 17946
all 17980
imp 17981 92
imp 928 17982
imp 17983 92
imp 17984 92
imp 4706 17985
imp 17986 92
imp 17979 17987
imp 17970 17988
all 17989
imp 13632 4639
+ 7830 20
= 17992 136
imp 17993 92
all 17994
imp 17995 92
imp 17996 92
imp 1428 17997
imp 17998 92
imp 6532 17999
imp 18000 92
imp 17991 18001
imp 18002 92
imp 6408 424
imp 575 18004
all 18005
imp 18006 92
imp 6339 18007
imp 18008 92
imp 18009 92
imp 424 18010
imp 18011 92
imp 6408 4495
all 18013
imp 18014 92
imp 575 18015
imp 18016 92
imp 18017 92
imp 6339 18018
imp 18019 92
imp 18012 18020
imp 18003 18021
all 18022
all 18023
spec 4669 136 5550
spec 18024 20 18025
spec 17990 8 18026
spec 17956 0 18027
mp 4656 18028 5550
mp 4619 18029 5550
mp 4664 17932 18030
intro 18031
mp 17931 5550 18032
intro 18033
gen 18034
mp 17882 17920 18035
intro 18036
dne 18037
mp 17880 5550 18038
intro 18039
gen 18040
mp 17875 17877 18041
intro 18042
dne 18043
mp 4673 5550 18044
intro 18045
subst 17850 1 8 12757 17854
mp 17836 17837 18047
intro 18048
mp 4673 5550 18049
intro 18050
mp 503 18046 18051
intro 18052
dne 18053
intro 18054
gen 18055
gen 18056
intro 18057
gen 18058
mp 17824 17861 18059
mp 4677 17815 18060
intro 18061
imp 928 17946
all 18063
imp 18064 92
imp 928 18065
imp 18066 92
imp 18067 92
imp 1041 18068
imp 18069 92
imp 18070 17928
imp 4706 4486
all 18072
imp 18073 92
imp 424 18074
imp 18075 92
imp 18076 92
imp 928 18077
imp 18078 92
imp 575 17946
all 18080
imp 18081 92
imp 928 18082
imp 18083 92
imp 18084 92
imp 424 18085
imp 18086 92
imp 18079 18087
all 18088
spec 4506 20 5550
spec 18089 136 18090
spec 18071 0 18091
+ 151 4536
= 4545 18093
imp 18094 92
all 18095
imp 18096 92
imp 18097 92
all 18098
imp 18099 92
+ 151 17573
+ 733 7703
= 18101 18102
imp 18103 92
all 18104
imp 18105 92
imp 18106 92
all 18107
imp 18108 92
imp 17954 18070
imp 18109 18110
+ 733 6533
+ 136 7830
= 18112 18113
imp 18114 92
all 18115
imp 18116 92
imp 18117 92
all 18118
imp 18119 92
imp 928 17971
all 18121
imp 18122 92
imp 4706 18123
imp 18124 92
imp 18125 92
imp 1041 18126
imp 18127 92
imp 18128 17979
imp 18120 18129
all 18130
+ 151 6698
+ 136 7925
= 18132 18133
imp 18134 92
all 18135
imp 18136 92
imp 18137 92
all 18138
imp 18139 92
imp 1041 18004
all 18141
imp 18142 92
imp 6339 18143
imp 18144 92
imp 18145 92
imp 575 18146
imp 18147 92
imp 18148 18012
imp 18140 18149
all 18150
all 18151
spec 4624 136 5550
spec 18152 8 18153
spec 18131 20 18154
spec 18111 0 18155
imp 1887 668
+ 4536 8
= 18158 151
imp 18159 92
all 18160
imp 18161 92
imp 18162 92
imp 767 18163
imp 18164 92
imp 6374 18165
imp 18166 92
imp 18157 18167
imp 18168 92
+ 20 17573
= 18170 18102
imp 18171 92
all 18172
imp 18173 92
imp 18174 92
all 18175
imp 18176 92
imp 18169 18177
imp 502 9606
= 689 733
imp 18180 92
all 18181
imp 18182 92
imp 18183 92
imp 351 18184
imp 18185 92
imp 456 18186
imp 18187 92
imp 18179 18188
imp 18189 92
+ 1056 670
= 4522 18191
imp 18192 92
all 18193
imp 18194 92
imp 18195 92
all 18196
imp 18197 92
imp 18190 18198
all 18199
spec 4636 20 5550
spec 18200 136 18201
spec 18178 8 18202
mp 4656 18203 5550
mp 18100 18156 18204
mp 4619 18205 5550
mp 4611 18092 18206
intro 18207
intro 18208
gen 18209
gen 18210
gen 18211
gen 18212
mp 4670 18062 18213
intro 18214
imp 630 215
+ 172 0
= 18217 151
imp 18218 92
imp 639 18219
imp 18220 92
imp 18221 92
all 18222
imp 18223 92
imp 635 18224
imp 18225 92
imp 18216 18226
imp 18227 92
imp 18228 92
all 18229
= 616 733
imp 18231 92
imp 615 18232
imp 18233 92
imp 18234 92
all 18235
imp 18236 92
imp 456 18237
imp 18238 92
imp 658 18239
imp 18240 92
imp 18241 92
all 18242
imp 18243 92
spec 666 20 5550
spec 18244 8 18245
+ 733 4568
= 4567 18247
imp 18248 92
all 18249
imp 18250 92
imp 18251 92
all 18252
imp 18253 92
spec 18252 0 5550
+ 8 73
+ 136 14113
= 18256 18257
spec 4628 1 5550
= 4522 0
+ 172 20
= 18261 0
* 136 1
+ 151 18263
= 0 18264
= 18264 0
= 18264 152
refl 18257
law 18268
subst 18267 14113 1 14115 18269
subst 18266 12265 136 12269 18270
subst 18265 18257 136 18271 18269
imp 630 11836
+ 670 20
= 18274 151
imp 18275 92
all 18276
imp 18277 92
imp 18278 92
imp 1258 18279
imp 18280 92
imp 635 18281
imp 18282 92
imp 18273 18283
imp 18284 92
imp 4638 502
= 171 733
imp 18287 92
imp 767 18288
imp 18289 92
imp 18290 92
all 18291
imp 18292 92
imp 920 18293
imp 18294 92
imp 18286 18295
imp 18296 92
imp 4638 9606
+ 4568 8
= 18299 733
imp 18300 92
all 18301
imp 18302 92
imp 18303 92
imp 639 18304
imp 18305 92
imp 920 18306
imp 18307 92
imp 18298 18308
imp 18309 92
imp 18310 18218
imp 18297 18311
imp 1887 502
= 10 1056
imp 18314 92
all 18315
imp 18316 92
+ 6362 0
= 18318 1056
imp 18319 92
imp 18317 18320
imp 18321 92
imp 18322 92
all 18323
imp 18324 92
imp 6374 18325
imp 18326 92
imp 18313 18327
imp 18328 92
imp 1887 4895
= 18158 1056
imp 18331 92
all 18332
imp 18333 92
imp 18334 92
imp 767 18335
imp 18336 92
imp 6374 18337
imp 18338 92
imp 18330 18339
imp 18340 92
imp 18341 770
imp 18329 18342
all 18343
= 641 1063
imp 18345 92
imp 639 18346
imp 18347 92
imp 18348 92
all 18349
imp 18350 92
imp 635 18351
imp 18352 92
imp 631 18353
imp 18354 92
imp 630 14712
= 671 1063
imp 18357 92
all 18358
imp 18359 92
imp 18360 92
imp 615 18361
imp 18362 92
imp 635 18363
imp 18364 92
imp 18356 18365
imp 18366 92
= 616 1056
imp 18367 18368
imp 18355 18369
all 18370
all 18371
spec 798 136 5550
spec 18372 20 18373
spec 18344 0 18374
spec 18312 8 18375
mp 18228 18376 5550
mp 18285 18377 5550
subst 18262 136 18257 18272 18378
+ 13524 8
= 0 18261
= 18261 45
refl 689
law 18383
subst 18382 73 13524 14362 18384
subst 18381 689 18380 18385 18384
+ 8 13524
spec 16219 13524 16220
= 4522 28
refl 18256
law 18390
subst 18389 73 13524 14362 18391
subst 18260 18387 18380 18388 18392
subst 18260 18380 689 18386 18393
subst 18260 689 18257 18379 18394
mp 18258 18259 18395
intro 18396
mp 4630 18255 18397
intro 18398
mp 18254 5550 18399
intro 18400
gen 18401
mp 18230 18246 18402
intro 18403
dne 18404
intro 18405
gen 18406
gen 18407
gen 18408
mp 4637 18215 18409
intro 18410
+ 136 72
+ 1 73
= 18412 18413
imp 18414 92
all 18415
imp 18416 92
imp 18417 92
all 18418
imp 18419 92
spec 4532 0 5550
spec 4531 8 18421
+ 151 72
= 18423 18413
imp 18424 92
all 18425
imp 18426 92
imp 18427 92
all 18428
imp 18429 92
+ 151 73
= 18412 18431
imp 18432 92
all 18433
imp 18434 92
imp 18435 92
all 18436
imp 18437 92
+ 151 172
+ 733 670
= 18439 18440
imp 18441 92
all 18442
imp 18443 92
imp 18444 92
all 18445
imp 18446 92
+ 733 172
+ 20 670
= 18448 18449
imp 18450 92
all 18451
imp 18452 92
imp 18453 92
all 18454
imp 18455 92
= 18439 18449
imp 18457 92
all 18458
imp 18459 92
imp 18460 92
all 18461
imp 18462 92
imp 18456 18463
imp 18447 18464
+ 733 768
= 18466 4578
imp 18467 92
all 18468
imp 18469 92
imp 18470 92
all 18471
imp 18472 92
= 18466 4569
imp 18474 92
all 18475
imp 18476 92
imp 18477 92
all 18478
imp 18479 92
imp 4576 18480
imp 18473 18481
all 18482
spec 4565 0 5550
spec 4564 8 18484
spec 18483 20 18485
spec 18465 1 18486
+ 136 73
= 18423 18488
imp 18489 92
all 18490
imp 18491 92
imp 18492 92
all 18493
imp 18494 92
= 4522 18440
imp 18496 92
all 18497
imp 18498 92
imp 18499 92
all 18500
imp 18501 92
imp 18456 18502
spec 4588 0 5550
spec 4587 20 18504
spec 18503 8 18505
= 73 733
imp 18507 92
all 18508
imp 18509 92
+ 733 17573
+ 20 7703
= 18511 18512
imp 18513 92
all 18514
imp 18515 92
imp 18516 92
all 18517
imp 18518 92
imp 18519 18456
imp 18510 18520
= 670 1056
imp 18522 92
all 18523
imp 18524 92
+ 136 6533
+ 20 7830
= 18526 18527
imp 18528 92
all 18529
imp 18530 92
imp 18531 92
all 18532
imp 18533 92
imp 18534 4576
imp 18525 18535
all 18536
spec 4598 0 5550
spec 4597 136 18538
spec 18537 20 18539
spec 18521 8 18540
mp 4608 5550 5550
intro 18542
intro 18543
mp 4610 5550 18544
intro 18545
dne 18546
mp 1041 5550 5550
intro 18548
intro 18549
mp 4607 18547 18550
intro 18551
dne 18552
mp 1041 18541 18553
mp 4544 18554 5550
mp 18495 18506 18555
mp 18438 18487 18556
spec 4601 0 5550
spec 4600 20 18558
intro 12404
mp 4610 5550 18560
intro 18561
dne 18562
mp 575 18559 18563
mp 18430 18557 18564
mp 18420 18422 18565
mp 424 5550 18566
mp 1041 5550 18553
imp 4706 575
imp 928 18569
all 18570
imp 18571 92
imp 18510 18572
imp 18573 92
imp 18574 92
imp 12162 18575
mp 18574 5550 5550
intro 18577
intro 18578
mp 18576 5550 18579
intro 18580
dne 18581
mp 18571 5550 5550
intro 18583
intro 18584
mp 18573 18582 18585
intro 18586
dne 18587
spec 18570 0 18588
+ 733 72
= 18590 18413
imp 18591 92
all 18592
imp 18593 92
imp 18594 92
all 18595
imp 18596 92
spec 4531 136 18421
= 18590 18431
imp 18599 92
all 18600
imp 18601 92
imp 18602 92
all 18603
imp 18604 92
+ 1056 172
= 18606 18440
imp 18607 92
all 18608
imp 18609 92
imp 18610 92
all 18611
imp 18612 92
= 18606 18449
imp 18614 92
all 18615
imp 18616 92
imp 18617 92
all 18618
imp 18619 92
imp 18456 18620
imp 18613 18621
+ 1063 768
= 18623 4578
imp 18624 92
all 18625
imp 18626 92
imp 18627 92
all 18628
imp 18629 92
= 18623 4569
imp 18631 92
all 18632
imp 18633 92
imp 18634 92
all 18635
imp 18636 92
imp 4576 18637
imp 18630 18638
all 18639
spec 4564 136 18484
spec 18640 20 18641
spec 18622 1 18642
+ 733 73
= 18423 18644
imp 18645 92
all 18646
imp 18647 92
imp 18648 92
all 18649
imp 18650 92
spec 18503 136 18505
= 73 1056
imp 18653 92
all 18654
imp 18655 92
= 18112 18527
imp 18657 92
all 18658
imp 18659 92
imp 18660 92
all 18661
imp 18662 92
imp 18663 18456
imp 18656 18664
= 670 1063
imp 18666 92
all 18667
imp 18668 92
+ 136 6698
+ 20 7925
= 18670 18671
imp 18672 92
all 18673
imp 18674 92
imp 18675 92
all 18676
imp 18677 92
imp 18678 4576
imp 18669 18679
all 18680
spec 4597 151 18538
spec 18681 20 18682
spec 18665 136 18683
mp 928 18684 5550
+ 151 7703
= 18511 18686
imp 18687 92
all 18688
imp 18689 92
imp 18690 92
all 18691
imp 18692 92
+ 1056 6533
= 18694 18527
imp 18695 92
all 18696
imp 18697 92
imp 18698 92
all 18699
imp 18700 92
+ 20 6533
+ 1056 7830
= 18702 18703
imp 18704 92
all 18705
imp 18706 92
imp 18707 92
all 18708
imp 18709 92
imp 18701 18710
+ 20 6698
= 18712 18133
imp 18713 92
all 18714
imp 18715 92
imp 18716 92
all 18717
imp 18718 92
imp 18678 18719
all 18720
spec 4588 151 5550
spec 18721 136 18722
spec 18711 20 18723
mp 18693 18724 5550
mp 18109 18685 18725
mp 18651 18652 18726
mp 18605 18643 18727
mp 575 18559 5550
mp 18430 18728 18729
mp 18597 18598 18730
mp 1041 18589 18731
mp 928 18732 5550
intro 18733
intro 18734
gen 18735
mp 4613 18568 18736
intro 18737
mp 4616 18567 18738
intro 18739
intro 18740
intro 18741
gen 18742
gen 18743
gen 18744
gen 18745
mp 4625 18411 18746
intro 18747
+ 1 4568
= 4567 18749
imp 18750 92
all 18751
imp 18752 92
imp 18753 92
all 18754
imp 18755 92
+ 20 18263
= 18757 4523
imp 18758 92
all 18759
imp 18760 92
spec 18754 1 5550
+ 8 14113
= 18763 18413
spec 18759 0 5550
= 18757 0
= 172 0
+ 1 172
= 0 18768
= 18768 0
+ 1 13524
spec 6 13524 5550
= 18768 5
refl 18413
law 18774
subst 18773 73 13524 14362 18775
subst 18770 18771 13524 18772 18776
subst 18769 18413 13524 18777 18775
subst 18767 13524 18413 18778 14362
subst 13432 73 8 5550 13434
subst 775 73 18413 18779 18780
= 18757 28
refl 18763
law 18783
subst 18782 14113 1 14115 18784
subst 18766 16225 8 16230 18785
subst 18766 8 18413 18781 18786
mp 18764 18765 18787
intro 18788
mp 18761 18762 18789
intro 18790
mp 18756 5550 18791
intro 18792
gen 18793
mp 413 5550 18794
intro 18795
dne 18796
intro 18797
gen 18798
gen 18799
mp 4602 18748 18800
intro 18801
+ 136 7703
= 18101 18803
imp 18804 92
all 18805
imp 18806 92
imp 18807 92
all 18808
imp 18809 92
+ 151 7830
= 18112 18811
imp 18812 92
all 18813
imp 18814 92
imp 18815 92
all 18816
imp 18817 92
+ 1056 6698
+ 733 7925
= 18819 18820
imp 18821 92
all 18822
imp 18823 92
imp 18824 92
all 18825
imp 18826 92
* 1063 640
+ 733 18828
= 18829 18811
imp 18830 92
all 18831
imp 18832 92
spec 18825 72 5550
* 1056 72
+ 151 18835
* 1056 73
+ 136 18837
= 18836 18838
spec 18831 73 5550
= 18829 0
* 14899 8
+ 151 18842
* 1063 136
* 18844 20
+ 733 18845
= 18846 0
+ 733 14899
= 18848 0
= 18101 0
+ 136 17572
* 18844 8
+ 151 18852
= 18853 0
* 20 1056
* 0 18855
+ 18856 136
* 1063 172
+ 151 18858
= 0 18859
= 18859 0
+ 136 18856
spec 12260 18856 12261
= 18859 152
= 18858 0
* 1056 13524
* 1063 3362
= 18867 0
* 0 14899
* 8 18844
= 18870 62
* 0 1063
= 7830 18872
spec 69 1056 5550
spec 18873 20 18874
refl 18869
law 18876
subst 18871 14899 18855 18875 18877
* 0 1056
* 18879 20
* 1276 0
* 8 7830
= 18881 18882
spec 88 1056 10574
spec 18883 20 18884
* 7703 20
* 6533 136
= 18887 1475
spec 18873 0 18874
refl 18886
law 18890
subst 18888 7703 18879 18889 18891
= 0 18887
* 6533 0
* 1063 62
= 18894 18895
* 6698 0
* 1208 62
= 18897 18898
all 18899
spec 89 1056 5550
spec 18900 0 18901
spec 18896 20 18902
subst 18893 18886 18866 18903 18891
subst 18868 18886 18880 18892 18904
subst 18868 18880 18869 18885 18905
subst 18868 18869 18856 18878 18906
= 18858 7830
refl 18837
law 18909
subst 18908 73 13524 14362 18910
subst 18865 18866 18856 18907 18911
refl 18838
law 18913
subst 18864 18837 18856 18912 18914
subst 18861 18862 18857 18863 18915
subst 18860 18838 18857 18916 18914
= 18853 152
= 18852 0
* 18855 0
* 136 1063
* 18921 8
= 18922 0
* 20 18879
* 136 1276
= 18925 0
* 13524 1056
spec 14357 1056 14358
* 73 1056
* 172 1063
= 18930 18872
refl 18929
law 18932
subst 18931 73 13524 14362 18933
= 0 18930
spec 12688 1056 14367
subst 18935 18929 18924 18936 18933
subst 18926 18929 18927 18934 18937
subst 18926 18927 18856 18928 18938
* 20 7703
* 136 6533
= 18941 670
refl 18940
law 18943
subst 18942 7703 18879 18889 18944
* 18921 0
* 136 7830
= 18946 18947
spec 12647 1056 12648
spec 18948 0 18949
subst 18923 18940 18924 18945 18950
subst 18923 18924 18856 18939 18951
= 18852 67
refl 17572
law 18954
subst 18953 14899 18855 18875 18955
subst 18919 18920 18856 18952 18956
refl 18851
law 18958
subst 18918 17572 18856 18957 18959
subst 18854 18862 18857 18863 18960
subst 18854 18857 18838 18917 18961
+ 151 67
= 18101 18963
= 0 18844
refl 14899
law 18966
subst 18965 14899 733 5550 18967
refl 4537
law 18969
subst 18964 733 14899 18968 18970
subst 18850 18851 18838 18962 18971
subst 18849 4537 18838 18972 5550
+ 733 13524
= 18846 18974
refl 18843
law 18976
subst 18975 14899 733 5550 18977
subst 18847 4535 18838 18973 18978
* 8 18855
+ 18980 151
= 0 18846
+ 151 18980
spec 11153 18980 11154
= 18846 2916
= 18845 0
* 18855 8
* 18921 20
= 18988 0
* 20 1355
* 20 1063
* 136 18991
= 18992 0
* 12792 1056
spec 12799 1056 12800
* 72 1056
* 640 1063
= 18997 18872
refl 18996
law 18999
subst 18998 72 12792 12806 19000
= 0 18997
spec 12812 1056 12813
subst 19002 18996 18990 19003 19000
subst 18993 18996 18994 19001 19004
subst 18993 18994 18980 18995 19005
* 20 17573
* 1063 20
* 136 19008
= 19009 670
spec 18873 8 18874
refl 19007
law 19012
subst 19010 17573 1355 19011 19013
spec 18948 8 18949
subst 18989 19007 18990 19014 19015
subst 18989 18990 18980 19006 19016
= 18845 13524
refl 18842
law 19019
subst 19018 14899 18855 18875 19020
subst 18986 18987 18980 19017 19021
subst 18985 18842 18980 19022 18977
subst 18847 18983 18981 18984 19023
subst 18982 18843 18981 19024 18977
= 18829 2916
= 18828 0
* 1056 12792
* 1063 4726
= 19029 0
* 8 14899
* 20 18844
= 19032 73
refl 19031
law 19034
subst 19033 14899 18855 18875 19035
* 1355 20
* 18991 0
* 20 7830
= 19038 19039
spec 12689 1056 12690
spec 19040 20 19041
* 17573 20
* 19008 136
= 19044 1475
refl 19043
law 19046
subst 19045 17573 1355 19011 19047
= 0 19044
* 19008 0
* 1063 73
= 19050 19051
spec 18900 8 18901
spec 19052 20 19053
subst 19049 19043 19028 19054 19047
subst 19030 19043 19037 19048 19055
subst 19030 19037 19031 19042 19056
subst 19030 19031 18980 19036 19057
= 18828 7830
refl 18835
law 19060
subst 19059 72 12792 12806 19061
subst 19027 19028 18980 19058 19062
refl 18836
law 19064
subst 19026 18835 18980 19063 19065
subst 18841 18983 18981 18984 19066
subst 18841 18981 18843 19025 19067
subst 18841 18843 18838 18979 19068
mp 18839 18840 19069
intro 19070
mp 18833 18834 19071
intro 19072
mp 18827 5550 19073
intro 19074
gen 19075
mp 4540 5550 19076
intro 19077
dne 19078
mp 18818 5550 19079
intro 19080
gen 19081
mp 4543 5550 19082
intro 19083
dne 19084
mp 18810 5550 19085
intro 19086
gen 19087
mp 4592 5550 19088
intro 19089
dne 19090
intro 19091
intro 19092
gen 19093
gen 19094
gen 19095
gen 19096
mp 4599 18802 19097
intro 19098
spec 18107 0 5550
= 4569 4567
spec 18095 8 5550
+ 151 6362
= 0 19103
refl 4567
law 19105
subst 19104 4567 4569 5550 19106
mp 19101 19102 19107
intro 19108
mp 18097 19100 19109
intro 19110
mp 18109 5550 19111
intro 19112
gen 19113
mp 4572 5550 19114
intro 19115
dne 19116
mp 18100 5550 19117
intro 19118
gen 19119
mp 4575 5550 19120
intro 19121
dne 19122
intro 19123
gen 19124
gen 19125
gen 19126
mp 4589 19099 19127
intro 19128
= 18511 18803
imp 19130 92
all 19131
imp 19132 92
imp 19133 92
all 19134
imp 19135 92
= 18694 18811
imp 19137 92
all 19138
imp 19139 92
imp 19140 92
all 19141
imp 19142 92
+ 1063 6698
= 19144 18820
imp 19145 92
all 19146
imp 19147 92
imp 19148 92
all 19149
imp 19150 92
* 1241 8
+ 1208 19152
+ 1056 8060
= 19153 19154
imp 19155 92
all 19156
imp 19157 92
imp 19158 92
all 19159
imp 19160 92
* 1208 157
+ 1063 19162
= 19163 18820
imp 19164 92
all 19165
imp 19166 92
spec 19159 159 5550
* 1063 159
+ 1056 19169
* 1063 28
+ 151 19171
= 19170 19172
spec 19165 28 5550
= 19163 0
+ 1056 18844
+ 19176 6533
* 1208 151
+ 1063 19178
* 1208 20
+ 19179 19180
= 19181 0
+ 733 19008
+ 19183 6533
* 1208 136
+ 1056 19185
+ 19186 19180
= 19187 0
+ 18112 19008
+ 1056 19180
+ 19190 19185
= 19191 0
+ 18811 19008
+ 733 6698
+ 19194 19185
= 19195 0
+ 18991 151
+ 18872 19197
* 1208 159
+ 733 19199
= 0 19200
= 19200 0
+ 18872 18991
+ 151 19203
* 136 1208
+ 1429 19205
+ 733 19206
= 19207 0
+ 151 18991
+ 18872 19209
+ 733 19205
+ 1429 19211
+ 1429 0
= 19212 19213
spec 11153 18991 11154
refl 19210
law 19216
subst 19214 19209 19197 19215 19217
+ 733 19213
+ 1429 2916
= 19219 19220
spec 10716 18872 10717
spec 19221 18991 19222
subst 19208 19210 19198 19218 19223
= 19200 2916
= 19199 0
* 1063 45
* 1208 16134
= 19228 0
+ 7830 19008
+ 6698 19185
= 19231 0
+ 18872 19008
+ 1429 19185
= 19234 19213
* 0 1208
= 7925 19236
spec 69 1063 5550
spec 19237 20 19238
refl 19233
law 19240
subst 19235 19008 18991 19239 19241
+ 0 19185
= 19231 19243
spec 19237 0 19238
refl 19230
law 19246
subst 19244 7830 18872 19245 19247
subst 19232 19233 19203 19242 19248
* 1208 11
+ 6698 7925
= 19250 19251
* 1241 11
+ 19152 8060
= 19253 19254
all 19255
spec 77 1063 5550
spec 19256 0 19257
spec 19252 20 19258
subst 19229 19230 19203 19249 19259
= 19199 7925
+ 0 136
= 137 19262
spec 18 20 5550
spec 19263 0 19264
refl 19171
law 19266
subst 19261 28 45 19265 19267
subst 19226 19227 19203 19260 19268
refl 19172
law 19270
subst 19225 19171 19203 19269 19271
subst 19202 19204 19198 19224 19272
subst 19201 19172 19198 19273 19271
+ 18872 151
+ 19275 18991
+ 1429 733
+ 19277 19205
= 19278 0
+ 19277 0
= 19280 19220
* 20 1241
+ 19282 8
+ 19283 0
+ 19282 11
= 19284 19285
all 19286
spec 26 18872 5550
spec 19287 151 19288
spec 19281 18991 19289
subst 19279 19210 19198 19218 19290
+ 19275 19008
+ 19277 19185
= 19293 19280
refl 19292
law 19295
subst 19294 19008 18991 19239 19296
= 19195 19243
= 19194 0
+ 151 18872
spec 11153 18872 11154
= 19194 2916
refl 18811
law 19303
subst 19302 7830 18872 19245 19304
subst 19299 19300 19275 19301 19305
refl 19193
law 19307
subst 19298 18811 19275 19306 19308
subst 19196 19292 19276 19297 19309
subst 19196 19276 19198 19291 19310
subst 19196 19198 19172 19274 19311
= 19191 19243
refl 19189
law 19314
subst 19313 18112 18811 5550 19315
subst 19192 19193 19172 19312 19316
+ 18991 733
+ 1276 19318
= 0 19191
+ 1276 733
+ 19321 18991
* 20 1208
+ 19323 1056
+ 19324 19205
= 19325 0
+ 733 18991
+ 1276 19327
+ 1056 19205
+ 19323 19329
+ 19323 0
= 19330 19331
+ 0 1056
= 1889 19333
spec 18 733 5550
spec 19334 18991 19335
refl 19328
law 19337
subst 19332 19327 19318 19336 19338
+ 19324 0
+ 19323 1889
= 19340 19341
* 136 1241
+ 19343 8
+ 19344 0
+ 19343 11
= 19345 19346
all 19347
spec 26 1276 5550
spec 19348 733 19349
spec 19342 18991 19350
subst 19326 19328 19319 19339 19351
+ 19321 19008
+ 19324 19185
= 19354 19340
refl 19353
law 19356
subst 19355 19008 18991 19239 19357
= 19190 0
+ 733 1276
spec 19334 1276 19335
= 19190 1889
spec 19237 8 19238
refl 18112
law 19364
subst 19362 6533 1276 19363 19365
subst 19359 19360 19321 19361 19366
subst 19313 18112 19321 19367 19315
subst 19192 19353 19322 19358 19368
subst 19192 19322 19319 19352 19369
subst 19320 19189 19319 19370 19315
+ 19318 1276
+ 19205 1056
+ 19373 19323
= 19374 0
+ 18991 19321
+ 19205 19331
+ 19205 0
+ 19323 19378
= 19377 19379
+ 10512 11
+ 10512 0
+ 8 19382
= 19381 19383
all 19384
spec 37 18991 5550
spec 19385 1276 19386
spec 19380 733 19387
+ 18991 19360
+ 1056 19323
+ 19205 19390
= 19391 19378
refl 19389
law 19393
subst 19392 19360 19321 19361 19394
+ 19373 0
+ 19205 1889
= 19396 19397
+ 10512 8
+ 19399 0
= 19400 19381
all 19401
spec 26 18991 5550
spec 19402 733 19403
spec 19398 1276 19404
subst 19375 19389 19376 19395 19405
subst 19375 19376 19319 19388 19406
+ 19318 6533
+ 19373 19180
= 19409 19396
refl 19408
law 19411
subst 19410 6533 1276 19363 19412
+ 0 19180
= 19187 19414
= 19186 0
= 19186 1889
refl 19183
law 19418
subst 19417 19008 18991 19239 19419
subst 19416 19327 19318 19336 19420
refl 19184
law 19422
subst 19415 19183 19318 19421 19423
subst 19188 19408 19372 19413 19424
subst 19188 19372 19319 19407 19425
subst 19188 19319 19189 19371 19426
subst 19188 19189 19172 19317 19427
= 19181 19414
refl 19177
law 19430
subst 19429 19176 19183 5550 19431
subst 19182 19184 19172 19428 19432
+ 18921 1056
+ 1276 19434
= 0 19181
+ 19434 1276
* 151 1208
+ 19438 1063
+ 19439 19323
= 19440 0
+ 1276 1056
+ 18921 19442
+ 19438 19331
+ 19438 0
+ 19323 19445
= 19444 19446
* 733 1241
+ 19448 11
+ 19448 0
+ 8 19450
= 19449 19451
all 19452
spec 37 18921 5550
spec 19453 1276 19454
spec 19447 1056 19455
+ 1056 1276
+ 18921 19457
+ 1063 19323
+ 19438 19459
= 19460 19445
+ 0 1063
= 6375 19462
spec 18 1056 5550
spec 19463 1276 19464
refl 19458
law 19466
subst 19461 19457 19442 19465 19467
+ 19439 0
+ 19438 6375
= 19469 19470
+ 19448 8
+ 19472 0
= 19473 19449
all 19474
spec 26 18921 5550
spec 19475 1056 19476
spec 19471 1276 19477
subst 19441 19458 19443 19468 19478
subst 19441 19443 19435 19456 19479
+ 19434 6533
+ 19439 19180
= 19482 19469
refl 19481
law 19484
subst 19483 6533 1276 19363 19485
= 19179 0
+ 1056 18921
spec 19463 18921 19464
= 19179 6375
spec 19237 136 19238
refl 19176
law 19492
subst 19490 18844 18921 19491 19493
subst 19487 19488 19434 19489 19494
subst 19429 19176 19434 19495 19431
subst 19182 19481 19437 19486 19496
subst 19182 19437 19435 19480 19497
subst 19436 19177 19435 19498 19431
+ 1276 18921
+ 1056 19500
+ 19323 19438
+ 1063 19502
= 19503 0
+ 1276 19488
+ 1063 19438
+ 19323 19506
= 19507 19331
refl 19505
law 19509
subst 19508 19488 19434 19489 19510
+ 1063 19331
+ 19323 6375
= 19512 19513
+ 1208 11
+ 8 6228
= 19515 19516
all 19517
spec 37 1056 5550
spec 19518 1276 19519
spec 19514 18921 19520
subst 19504 19505 19435 19511 19521
= 19163 6375
= 19162 0
* 1063 16134
* 1208 16139
= 19526 0
+ 6533 18844
+ 19180 19178
= 19529 0
+ 1276 18844
+ 19323 19178
= 19532 19331
refl 19531
law 19534
subst 19533 18844 18921 19491 19535
+ 0 19178
= 19529 19537
refl 19528
law 19539
subst 19538 6533 1276 19363 19540
subst 19530 19531 19500 19536 19541
* 1208 28
+ 19180 7925
= 19543 19544
spec 19256 8 19257
spec 19545 136 19546
subst 19527 19528 19500 19542 19547
= 19162 7925
refl 19169
law 19550
subst 19549 159 16134 16188 19551
subst 19524 19525 19500 19548 19552
refl 19170
law 19554
subst 19523 19169 19500 19553 19555
subst 19175 19501 19435 19522 19556
subst 19175 19435 19177 19499 19557
subst 19175 19177 19172 19433 19558
mp 19173 19174 19559
intro 19560
mp 19167 19168 19561
intro 19562
mp 19161 5550 19563
intro 19564
gen 19565
mp 18814 5550 19566
intro 19567
dne 19568
mp 19151 5550 19569
intro 19570
gen 19571
mp 18817 5550 19572
intro 19573
dne 19574
mp 19143 5550 19575
intro 19576
gen 19577
mp 4540 5550 19578
intro 19579
dne 19580
mp 19136 5550 19581
intro 19582
gen 19583
mp 4543 5550 19584
intro 19585
dne 19586
intro 19587
intro 19588
gen 19589
gen 19590
gen 19591
gen 19592
mp 4566 19129 19593
intro 19594
+ 136 170
= 4568 19596
imp 19597 92
all 19598
imp 19599 92
= 4568 170
imp 19601 92
all 19602
imp 19603 92
= 4536 16292
imp 19605 92
all 19606
imp 19607 92
= 4536 151
imp 19609 92
all 19610
imp 19611 92
imp 19608 19612
imp 4937 19613
= 7703 21
imp 19615 92
all 19616
imp 19617 92
imp 19618 14867
imp 14750 19619
all 19620
spec 4520 136 5550
spec 19621 20 19622
spec 19614 172 19623
= 172 172
spec 19602 8 5550
refl 172
law 19627
mp 19625 19626 19628
intro 19629
mp 19604 19624 19630
= 670 4522
spec 19598 0 5550
= 0 19596
refl 4522
law 19635
subst 19634 4522 4523 5550 19636
+ 1 768
= 0 19638
= 19638 0
+ 1 1475
spec 6 1475 5550
= 19638 5
refl 4523
law 19644
subst 19643 670 1475 12538 19645
subst 19640 19641 1475 19642 19646
subst 19639 4523 1475 19647 19645
subst 16506 1475 4523 19648 12538
subst 16506 4523 4522 19637 19649
mp 19632 19633 19650
intro 19651
mp 19600 19631 19652
mp 4593 5550 19653
intro 19654
gen 19655
mp 4526 5550 19656
intro 19657
dne 19658
mp 875 5550 19659
intro 19660
gen 19661
mp 4529 5550 19662
intro 19663
dne 19664
intro 19665
gen 19666
gen 19667
mp 4533 19595 19668
intro 19669
+ 8 20
= 670 19671
imp 19672 92
all 19673
imp 19674 92
= 4568 21
imp 19676 92
all 19677
imp 19678 92
imp 19679 5025
imp 9585 19680
= 4536 21
imp 19682 92
all 19683
imp 19684 92
imp 19685 4937
imp 12471 19686
all 19687
spec 4515 20 5550
spec 19688 0 19689
spec 19681 8 19690
mp 4458 19691 5550
spec 16219 0 16220
subst 5025 11 16 19693 5550
mp 19675 19692 19694
intro 19695
intro 19696
gen 19697
gen 19698
gen 19699
mp 4521 19670 19700
intro 19701
= 4568 4364
imp 19703 92
all 19704
= 4536 136
imp 19706 92
all 19707
imp 19708 92
+ 1596 0
= 19710 151
imp 19711 92
all 19712
imp 19713 92
spec 105 151 5550
subst 14750 1 20 12596 19715
intro 19716
spec 4474 20 5550
+ 136 151
+ 19719 0
+ 1 151
= 19720 19721
imp 19722 92
all 19723
imp 19724 92
+ 1 8
= 16340 19726
imp 19727 92
all 19728
imp 19729 92
= 152 1
imp 19731 92
all 19732
imp 19733 92
imp 19730 19734
+ 1023 0
= 19736 21
imp 19737 92
all 19738
imp 19739 92
imp 19740 4905
all 19741
spec 190 20 5550
spec 19742 1 19743
spec 19735 136 19744
= 19710 19721
imp 19746 92
all 19747
imp 19748 92
= 19720 1596
imp 19750 92
all 19751
imp 19752 92
+ 151 733
+ 19754 0
= 19755 2406
imp 19756 92
all 19757
imp 19758 92
= 3851 8
imp 19760 92
all 19761
imp 19762 92
= 19755 8
imp 19764 92
all 19765
imp 19766 92
imp 19763 19767
imp 19759 19768
+ 733 1056
+ 19770 0
= 19771 20
imp 19772 92
all 19773
imp 19774 92
= 19771 8
imp 19776 92
all 19777
imp 19778 92
imp 132 19779
imp 19775 19780
all 19781
+ 20 136
spec 149 19783 5550
spec 19782 4364 19784
spec 19769 2018 19785
= 19783 4364
= 19719 0
imp 19788 19767
spec 134 19783 5550
spec 19789 4364 19790
= 0 1596
spec 12260 20 12261
refl 4364
law 19794
subst 19792 4364 19783 19793 19795
mp 19787 19791 19796
mp 19753 19786 19797
= 152 19721
imp 19799 92
all 19800
imp 19801 92
= 3851 733
imp 19803 92
all 19804
imp 19805 92
imp 9749 19763
imp 19806 19807
+ 4963 0
= 19809 20
imp 19810 92
all 19811
imp 19812 92
= 19809 8
imp 19814 92
all 19815
imp 19816 92
imp 132 19817
imp 19813 19818
all 19819
spec 149 4364 5550
spec 19820 136 19821
spec 19808 2018 19822
mp 19714 19823 5550
= 136 2018
imp 10324 9749
spec 134 136 5550
spec 19826 2018 19827
= 0 19721
spec 6 136 5550
refl 2018
law 19831
subst 19829 2018 136 19830 19832
mp 19825 19828 19833
mp 19802 19824 19834
mp 19749 19798 19835
mp 19725 19745 19836
mp 9532 19718 19837
mp 630 19717 19838
intro 19839
+ 4534 0
= 19841 151
imp 19842 92
all 19843
imp 19844 92
= 19710 4534
imp 19846 92
all 19847
imp 19848 92
= 3851 14899
imp 19850 92
all 19851
imp 19852 92
+ 14899 0
= 19854 8
imp 19855 92
all 19856
imp 19857 92
imp 19858 19763
imp 19853 19859
spec 19820 4568 19821
spec 19860 136 19861
= 4364 4568
= 1596 0
imp 19864 19763
spec 134 4364 5550
spec 19865 4568 19866
= 0 4534
subst 19868 4568 4364 5550 14604
mp 19863 19867 19869
mp 19849 19862 19870
= 18318 151
imp 19872 92
all 19873
imp 19874 92
= 19841 6362
imp 19876 92
all 19877
imp 19878 92
= 19854 6391
imp 19880 92
all 19881
imp 19882 92
+ 6391 0
= 19884 8
imp 19885 92
all 19886
imp 19887 92
imp 19888 19858
imp 19883 19889
+ 18844 0
= 19891 20
imp 19892 92
all 19893
imp 19894 92
= 19891 8
imp 19896 92
all 19897
imp 19898 92
imp 132 19899
imp 19895 19900
all 19901
spec 149 4568 5550
spec 19902 768 19903
spec 19890 136 19904
= 2916 733
imp 19906 92
all 19907
imp 19908 92
= 19854 17573
imp 19910 92
all 19911
imp 19912 92
imp 132 19913
imp 9831 19914
+ 19008 0
= 19916 6533
imp 19917 92
all 19918
imp 19919 92
imp 132 19920
imp 9835 19921
all 19922
= 6228 136
imp 19924 92
all 19925
imp 19926 92
+ 19180 0
= 19928 172
imp 19929 92
all 19930
imp 19931 92
imp 132 19932
imp 19927 19933
all 19934
all 19935
spec 181 151 5550
spec 19936 151 19937
spec 19923 0 19938
spec 19915 8 19939
spec 110 151 5550
mp 19909 19940 19941
imp 891 887
spec 230 8 5550
spec 19943 0 19944
mp 224 19945 5550
mp 228 19942 19946
mp 19879 19905 19947
= 768 136
= 6362 0
imp 19950 19888
spec 134 768 5550
spec 19951 136 19952
mp 19949 19953 5550
mp 19875 19948 19954
mp 19845 19871 19955
mp 19714 19840 19956
mp 19709 5550 19957
intro 19958
= 7703 151
imp 19960 92
all 19961
imp 19962 92
spec 19961 0 5550
= 18093 1596
+ 0 17573
= 19966 12259
= 17573 151
imp 19967 19968
+ 0 19008
= 19970 16
= 19008 8
imp 19971 19972
all 19973
spec 49 4536 5550
spec 19974 136 19975
spec 19969 151 19976
= 18511 0
+ 6362 4536
+ 6391 17573
= 19980 0
* 733 28
* 1056 159
= 19983 0
= 19983 7703
refl 19982
law 19986
subst 19985 28 8 5550 19987
subst 19984 4534 1596 5550 19988
= 0 19983
* 1056 137
+ 6391 7703
= 19991 19992
* 1063 11
+ 6533 7830
= 19994 19995
all 19996
spec 77 733 5550
spec 19997 20 19998
spec 19993 0 19999
subst 19990 19982 19979 20000 19987
subst 19981 19982 1596 19989 20001
= 18511 19966
= 0 6391
refl 6362
law 20005
subst 20004 6362 151 5550 20006
refl 18093
law 20008
subst 20003 151 6362 20007 20009
subst 19978 19979 1596 20002 20010
mp 19965 19977 20011
mp 19706 19964 20012
intro 20013
mp 19963 5550 20014
intro 20015
gen 20016
mp 131 5550 20017
intro 20018
dne 20019
mp 19709 5550 20020
intro 20021
mp 224 19959 20022
intro 20023
dne 20024
mp 19709 5550 20025
intro 20026
gen 20027
mp 19705 5550 20028
intro 20029
dne 20030
mp 9585 5550 20031
intro 20032
gen 20033
mp 874 5550 20034
intro 20035
dne 20036
intro 20037
intro 20038
gen 20039
gen 20040
gen 20041
mp 4516 19702 20042
intro 20043
mp 4491 5550 5550
intro 20045
intro 20046
mp 4493 5550 20047
intro 20048
dne 20049
mp 4490 20050 17088
intro 20051
dne 20052
mp 424 5550 20053
mp 4493 5550 18560
intro 20055
dne 20056
mp 575 5550 20057
imp 1041 575
imp 928 20059
all 20060
imp 20061 92
imp 16962 20062
imp 20063 92
imp 20064 92
imp 12162 20065
mp 20064 5550 5550
intro 20067
intro 20068
mp 20066 5550 20069
intro 20070
dne 20071
mp 20061 5550 5550
intro 20073
intro 20074
mp 20063 20072 20075
intro 20076
dne 20077
spec 20060 0 20078
mp 1041 20079 5550
mp 575 20080 5550
intro 20081
intro 20082
gen 20083
mp 4497 20058 20084
intro 20085
mp 4500 20054 20086
intro 20087
intro 20088
gen 20089
gen 20090
gen 20091
mp 4507 20044 20092
intro 20093
mp 105 5550 17674
spec 95 0 5550
mp 95 5550 20096
intro 5550
intro 20098
gen 20099
mp 4478 20097 20100
intro 20101
mp 4481 20095 20102
intro 20103
gen 20104
mp 4485 20094 20105
intro 20106
spec 238 0 5550
spec 237 1 20108
mp 4473 20109 5550
mp 115 20110 16852
intro 20111
gen 20112
mp 4475 20107 20113
intro 20114
imp 351 4469
all 20116
all 20117
imp 16820 4469
spec 20117 217 5550
spec 20119 0 20120
mp 16816 20121 16832
gen 20122
intro 20123
all 20119
imp 20117 20125
all 20126
imp 2015 4469
all 20128
ind 20117
mp 20129 20130 16858
spec 533 0 5550
imp 12878 420
imp 511 20133
spec 234 54 5550
spec 20134 0 20135
mp 215 5550 16919
intro 20137
mp 12582 16901 20138
mp 511 20136 20139
refl 54
law 20141
subst 325 54 0 5550 20142
mp 325 5550 20143
intro 20144
mp 12878 20140 20145
mp 420 20132 20146
mp 432 20147 5550
imp 431 576
imp 20149 92
imp 20150 92
all 20151
imp 20152 92
imp 615 4469
spec 20154 0 5550
mp 351 20155 5550
mp 420 16728 5550
mp 12877 20157 16730
intro 20158
mp 326 20156 20159
imp 1041 92
imp 431 20161
imp 20162 92
imp 20163 92
all 20164
imp 20165 92
spec 20164 0 5550
spec 16964 20 16965
mp 424 20168 5550
mp 16962 20169 5550
mp 575 17094 20170
intro 20171
mp 20150 20167 20172
intro 20173
intro 20174
mp 424 20175 17091
intro 20176
mp 431 20177 17099
intro 20178
mp 4465 20179 5550
mp 20166 5550 20180
intro 20181
gen 20182
mp 4467 20160 20183
intro 20184
dne 20185
intro 20186
mp 351 5550 5550
intro 20188
intro 20189
mp 524 5550 20190
intro 20191
dne 20192
mp 351 20187 20193
intro 20194
mp 524 5550 11514
intro 20196
dne 20197
mp 420 20195 20198
intro 20199
mp 525 5550 5550
intro 20201
intro 20202
mp 527 5550 20203
intro 20204
dne 20205
mp 525 20200 20206
intro 20207
mp 527 5550 17088
intro 20209
dne 20210
mp 424 20208 20211
intro 20212
mp 528 20213 5550
mp 20153 5550 20214
intro 20215
gen 20216
mp 530 20148 20217
intro 20218
dne 20219
mp 4468 5550 20220
intro 20221
imp 95 92
imp 431 20223
imp 20224 92
spec 4466 0 5550
mp 95 17094 20096
intro 20227
mp 20225 20226 20228
intro 20229
mp 4468 5550 20230
intro 20231
mp 432 20222 20232
intro 20233
dne 20234
mp 4468 5550 20235
intro 20236
imp 4189 92
imp 606 20238
imp 20239 92
spec 4466 315 5550
mp 606 5550 5550
spec 105 315 5550
subst 4189 1 0 16786 20243
mp 4189 20242 20244
intro 20245
mp 20240 20241 20246
intro 20247
mp 4468 5550 20248
intro 20249
mp 216 20237 20250
intro 20251
dne 20252
intro 20253
intro 20254
imp 639 4469
spec 20256 0 5550
mp 615 20257 17140
intro 20258
gen 20259
mp 20117 20255 20260
intro 20261
gen 20262
intro 20263
gen 20264
mp 20127 20131 20265
mp 20118 20124 20266
mp 4470 20115 20267
intro 20268
= 12544 20
spec 19707 62 5550
* 733 72
= 20272 0
* 6362 8
= 20274 0
= 20274 67
refl 12543
law 20277
subst 20276 768 136 5550 20278
subst 20275 670 20 5550 20279
= 0 20274
= 17566 14308
* 17573 0
* 1056 62
= 20283 20284
all 20285
spec 89 151 5550
spec 20286 8 20287
spec 20282 0 20288
subst 20281 12543 12544 20289 20278
subst 20273 12543 20 20280 20290
mp 20270 20271 20291
intro 20292
mp 19709 5550 20293
intro 20294
gen 20295
mp 874 5550 20296
intro 20297
dne 20298
mp 9585 5550 20299
intro 20300
gen 20301
mp 874 5550 20302
intro 20303
dne 20304
intro 20305
intro 20306
gen 20307
gen 20308
gen 20309
mp 4463 20269 20310
intro 20311
= 545 1658
imp 20313 92
all 20314
imp 20315 92
imp 20316 4433
all 20317
all 20318
all 20319
imp 20320 92
imp 1412 20321
imp 20322 92
imp 20323 92
imp 823 20324
imp 20325 92
imp 20326 92
all 20327
imp 20328 92
imp 20329 92
all 20330
imp 20331 92
imp 20332 92
all 20333
imp 20334 92
imp 4452 20335
all 20336
= 316 15625
imp 20338 92
all 20339
imp 20340 92
= 62 15662
imp 20342 92
all 20343
imp 20344 92
= 0 15625
imp 326 20346
imp 20345 20347
all 20348
imp 20349 92
imp 20341 20350
imp 20351 92
+ 1056 20
s 20353
* 8 20354
= 0 20355
imp 20352 20356
imp 20352 92
imp 20358 425
imp 20359 92
imp 20357 20360
imp 20361 92
imp 4250 20362
imp 1017 20363
imp 4235 20364
all 20365
all 20366
all 20367
imp 20368 92
imp 1385 20369
imp 20370 92
imp 20371 92
imp 823 20372
imp 20373 92
imp 20374 92
all 20375
imp 20376 92
imp 20377 92
all 20378
imp 20379 92
imp 20380 92
all 20381
imp 20382 92
ind 4452
spec 20381 54 5550
spec 4296 0 5550
mp 4296 20385 20386
intro 20387
mp 20383 20384 20388
imp 4393 92
all 20390
imp 20391 92
imp 4373 92
all 20393
= 316 4365
imp 20395 92
all 20396
imp 20397 92
= 62 4348
imp 20399 92
all 20400
imp 20401 92
= 0 4365
imp 326 20403
imp 20402 20404
all 20405
imp 20406 92
imp 20398 20407
imp 20408 92
imp 20409 92
imp 20394 92
s 21
* 0 20412
= 0 20413
imp 20409 20414
= 0 0
imp 20410 20416
imp 20417 92
imp 20415 20418
imp 20419 92
spec 20393 0 5550
mp 20409 5550 5550
intro 20422
dne 20423
intro 20424
mp 20415 5550 20425
intro 10059
mp 20417 20426 20427
intro 20428
mp 20420 20421 20429
intro 20430
mp 20411 5550 20431
intro 20432
= 20413 20413
imp 20409 20434
= 20413 0
imp 20410 20436
imp 20437 92
imp 20435 20438
imp 20439 92
spec 20393 20413 5550
refl 20413
law 20442
intro 20443
mp 20435 5550 20444
mp 20437 20445 20425
intro 20446
mp 20440 20441 20447
intro 20448
mp 20411 5550 20449
intro 20450
mp 20410 20433 20451
intro 20452
dne 20453
* 10903 8
s 20455
= 545 20456
imp 20457 92
all 20458
imp 20459 92
* 0 20456
+ 20461 136
= 20 20462
imp 20463 92
all 20464
imp 20465 92
imp 20466 92
imp 20460 20467
imp 20468 92
= 545 1828
imp 20470 92
all 20471
imp 20472 92
imp 4250 5440
imp 1017 20474
imp 20473 20475
all 20476
all 20477
all 20478
imp 20479 92
imp 20469 20480
imp 20481 92
imp 20482 92
imp 823 20483
imp 20484 92
imp 20485 92
all 20486
imp 20487 92
imp 20488 92
all 20489
imp 20490 92
imp 20491 92
all 20492
imp 20493 92
spec 20492 0 5550
imp 5411 20475
all 20496
all 20497
all 20498
imp 20499 92
imp 15912 20500
imp 20501 92
imp 20502 92
imp 823 20503
imp 20504 92
imp 20505 92
all 20506
imp 20507 92
imp 20508 92
all 20509
imp 20510 92
= 316 3871
imp 20512 92
all 20513
imp 20514 92
= 62 5066
imp 20516 92
all 20517
imp 20518 92
= 0 3871
imp 326 20520
imp 20519 20521
all 20522
imp 20523 92
imp 20515 20524
imp 20525 92
* 20 4348
= 0 20527
imp 20526 20528
imp 20526 92
imp 20530 580
imp 20531 92
imp 20529 20532
imp 20533 92
imp 20534 20491
imp 20511 20535
imp 1673 6139
imp 20537 92
imp 20538 92
imp 823 20539
imp 20540 92
imp 20541 92
all 20542
imp 20543 92
imp 20544 92
all 20545
imp 20546 92
= 316 5066
imp 20548 92
all 20549
imp 20550 92
= 62 5337
imp 20552 92
all 20553
imp 20554 92
= 0 5066
imp 326 20556
imp 20555 20557
all 20558
imp 20559 92
imp 20551 20560
imp 20561 92
* 8 3871
= 0 20563
imp 20562 20564
imp 20562 92
imp 20566 425
imp 20567 92
imp 20565 20568
imp 20569 92
* 10960 8
s 20571
= 545 20572
imp 20573 92
all 20574
imp 20575 92
* 0 20572
+ 20577 136
= 20 20578
imp 20579 92
all 20580
imp 20581 92
imp 20582 92
imp 20576 20583
imp 20584 92
= 545 2231
imp 20586 92
all 20587
imp 20588 92
imp 20589 6134
all 20590
all 20591
all 20592
imp 20593 92
imp 20585 20594
imp 20595 92
imp 20596 92
imp 823 20597
imp 20598 92
imp 20599 92
all 20600
imp 20601 92
imp 20602 92
all 20603
imp 20604 92
imp 20570 20605
imp 20547 20606
all 20607
imp 4301 6183
all 20609
all 20610
all 20611
imp 20612 92
imp 1498 20613
imp 20614 92
imp 20615 92
imp 823 20616
imp 20617 92
imp 20618 92
all 20619
imp 20620 92
imp 20621 92
all 20622
imp 20623 92
imp 4377 6183
all 20625
all 20626
all 20627
imp 20628 92
imp 3349 20629
imp 20630 92
imp 20631 92
imp 823 20632
imp 20633 92
imp 20634 92
all 20635
imp 20636 92
imp 20637 92
all 20638
imp 20639 92
imp 20362 20640
imp 20624 20641
all 20642
all 20643
spec 4398 136 5550
spec 20644 20 20645
spec 20608 8 20646
spec 20536 0 20647
mp 4347 20648 5550
mp 4373 20649 5550
mp 4393 20495 20650
intro 20651
mp 20494 5550 20652
intro 20653
gen 20654
mp 20394 20454 20655
intro 20656
dne 20657
mp 20392 5550 20658
intro 20659
gen 20660
mp 4451 5550 20661
intro 20662
dne 20663
intro 20664
gen 20665
mp 20337 20389 20666
gen 20667
mp 4454 20312 20668
intro 20669
= 448 20456
imp 20671 92
all 20672
imp 20673 92
+ 20461 151
= 20 20675
imp 20676 92
all 20677
imp 20678 92
imp 20679 92
imp 20674 20680
imp 20681 92
imp 20682 20480
imp 20683 92
imp 20684 92
imp 823 20685
imp 20686 92
imp 20687 92
all 20688
imp 20689 92
imp 20690 92
all 20691
imp 20692 92
= 1622 20572
imp 20694 92
all 20695
imp 20696 92
+ 20577 733
= 20 20698
imp 20699 92
all 20700
imp 20701 92
imp 20702 92
imp 20697 20703
imp 20704 92
imp 20705 20594
imp 20706 92
imp 20707 92
imp 823 20708
imp 20709 92
imp 20710 92
all 20711
imp 20712 92
imp 20713 92
all 20714
imp 20715 92
= 193 1828
imp 20717 92
all 20718
imp 20719 92
imp 11386 303
imp 20720 20721
all 20722
all 20723
imp 20724 92
imp 20705 20725
imp 20726 92
imp 20727 92
all 20728
imp 20729 92
imp 20730 92
all 20731
s 1623
* 20733 8
s 20734
= 545 20735
imp 20736 92
all 20737
imp 20738 92
* 0 20735
+ 20740 136
= 20 20741
imp 20742 92
all 20743
imp 20744 92
imp 20745 92
imp 20739 20746
imp 20747 92
= 193 2231
imp 20749 92
all 20750
imp 20751 92
imp 1072 303
imp 20752 20753
all 20754
all 20755
imp 20756 92
imp 20748 20757
imp 20758 92
imp 20759 92
all 20760
imp 20761 92
imp 20762 92
all 20763
imp 20764 92
= 1241 1210
imp 20766 92
all 20767
imp 20768 92
imp 20769 92
imp 1207 20770
imp 20771 92
imp 20772 303
imp 1201 20773
all 20774
all 20775
imp 20776 92
imp 1197 20777
imp 20778 92
imp 20779 92
all 20780
imp 20781 92
imp 20782 92
all 20783
imp 20784 92
all 20785
all 20786
spec 1233 8 5550
spec 20787 0 20788
spec 1231 447 20789
spec 20765 20 20790
= 2910 20735
imp 20792 92
all 20793
imp 20794 92
+ 20740 1056
= 20 20796
imp 20797 92
all 20798
imp 20799 92
imp 20800 92
imp 20795 20801
imp 20802 92
= 545 2196
imp 20804 92
all 20805
imp 20806 92
imp 20807 6183
all 20808
all 20809
all 20810
imp 20811 92
imp 20803 20812
imp 20813 92
imp 20814 92
imp 823 20815
imp 20816 92
imp 20817 92
all 20818
imp 20819 92
imp 20820 92
all 20821
imp 20822 92
= 1882 2639
imp 20824 92
all 20825
imp 20826 92
+ 2644 1063
= 20 20828
imp 20829 92
all 20830
imp 20831 92
imp 20832 92
imp 20827 20833
imp 20834 92
= 545 1942
imp 20836 92
all 20837
imp 20838 92
imp 4250 7823
imp 1017 20840
imp 20839 20841
all 20842
all 20843
all 20844
imp 20845 92
imp 20835 20846
imp 20847 92
imp 20848 92
imp 823 20849
imp 20850 92
imp 20851 92
all 20852
imp 20853 92
imp 20854 92
all 20855
imp 20856 92
= 136 816
imp 20858 92
all 20859
imp 20860 92
imp 20861 92
imp 814 20862
imp 20863 92
= 136 20796
imp 20865 92
all 20866
imp 20867 92
imp 20868 92
imp 20795 20869
imp 20870 92
= 1056 1010
imp 20872 92
all 20873
imp 20874 92
imp 20875 92
imp 1008 20876
imp 20877 92
= 1056 4243
imp 20879 92
all 20880
imp 20881 92
imp 20882 92
imp 4241 20883
imp 20884 92
imp 20885 6181
imp 20878 20886
imp 20807 20887
all 20888
all 20889
all 20890
imp 20891 92
imp 20871 20892
imp 20893 92
imp 20894 92
imp 20864 20895
imp 20896 92
imp 20897 92
all 20898
imp 20899 92
spec 20855 8 5550
spec 20898 0 5550
= 255 1658
imp 20903 92
all 20904
imp 20905 92
= 255 1623
imp 20907 92
all 20908
imp 20909 92
= 10 4036
imp 20911 92
all 20912
imp 20913 92
+ 4041 8
= 136 20915
imp 20916 92
all 20917
imp 20918 92
imp 20919 92
imp 20914 20920
imp 20921 92
imp 10002 20922
imp 20910 20923
spec 20723 1 5550
spec 20924 54 20925
spec 259 1056 5550
mp 20906 20926 20927
mp 5195 20928 5550
mp 823 5550 20929
mp 20705 5550 5550
= 20 1241
imp 20932 92
= 448 1820
imp 20934 92
all 20935
imp 20936 92
= 545 11594
imp 20938 92
all 20939
imp 20940 92
+ 11599 136
= 1208 20942
imp 20943 92
all 20944
imp 20945 92
imp 20946 92
imp 20941 20947
imp 20948 92
= 316 6111
imp 20950 92
all 20951
imp 20952 92
= 62 7042
imp 20954 92
all 20955
imp 20956 92
= 0 6111
imp 326 20958
imp 20957 20959
all 20960
imp 20961 92
imp 20953 20962
imp 20963 92
* 20 6105
= 0 20965
imp 20964 20966
imp 20964 92
imp 20968 580
imp 20969 92
imp 20967 20970
imp 20971 92
imp 11622 20972
imp 20949 20973
imp 20937 20974
= 1622 1941
imp 20976 92
all 20977
imp 20978 92
= 316 7042
imp 20980 92
all 20981
imp 20982 92
= 62 8228
imp 20984 92
all 20985
imp 20986 92
= 0 7042
imp 326 20988
imp 20987 20989
all 20990
imp 20991 92
imp 20983 20992
imp 20993 92
* 8 6111
= 0 20995
imp 20994 20996
imp 20994 92
imp 20998 425
imp 20999 92
imp 20997 21000
imp 21001 92
imp 11659 21002
imp 11644 21003
imp 20979 21004
all 21005
imp 11693 7918
imp 11678 21007
imp 7890 21008
all 21009
all 21010
spec 21011 20 5550
spec 21006 8 21012
spec 20975 0 21013
mp 6103 21014 5550
imp 2303 1251
all 21016
all 21017
* 192 1241
s 21019
= 10 21020
imp 21021 92
all 21022
imp 21023 92
* 0 21020
+ 21025 8
= 1598 21026
imp 21027 92
all 21028
imp 21029 92
imp 21030 92
imp 21024 21031
imp 21032 92
imp 21033 1217
imp 2374 21034
all 21035
all 21036
= 448 2196
imp 21038 92
all 21039
imp 21040 92
imp 9337 11734
imp 21041 21042
imp 21037 21043
= 193 6278
imp 21045 92
all 21046
imp 21047 92
* 192 1598
s 21049
= 10 21050
imp 21051 92
all 21052
imp 21053 92
* 0 21050
+ 21055 8
= 1820 21056
imp 21057 92
all 21058
imp 21059 92
imp 21060 92
imp 21054 21061
imp 21062 92
imp 21063 1250
imp 21048 21064
all 21065
all 21066
imp 1072 1250
imp 2303 21068
imp 21067 21069
all 21070
* 192 1820
s 21072
= 10 21073
imp 21074 92
all 21075
imp 21076 92
* 0 21073
+ 21078 8
= 1941 21079
imp 21080 92
all 21081
imp 21082 92
imp 21083 92
imp 21077 21084
imp 21085 92
imp 21086 21033
imp 1055 21087
all 21088
all 21089
imp 1217 21033
imp 1258 21091
imp 21090 21092
all 21093
all 21094
* 192 1941
s 21096
= 10 21097
imp 21098 92
all 21099
imp 21100 92
* 0 21097
+ 21102 8
= 1904 21103
imp 21104 92
all 21105
imp 21106 92
imp 21107 92
imp 21101 21108
imp 21109 92
= 1820 1065
imp 21111 92
all 21112
imp 21113 92
imp 21114 92
imp 1062 21115
imp 21116 92
imp 21110 21117
imp 1055 21118
all 21119
all 21120
= 1241 1162
imp 21122 92
all 21123
imp 21124 92
imp 21125 92
imp 1160 21126
imp 21127 92
imp 21128 21063
imp 1258 21129
imp 21121 21130
all 21131
all 21132
all 21133
* 192 1904
s 21135
= 10 21136
imp 21137 92
all 21138
imp 21139 92
* 0 21136
+ 21141 8
= 1933 21142
imp 21143 92
all 21144
imp 21145 92
imp 21146 92
imp 21140 21147
imp 21148 92
imp 21149 1072
imp 1055 21150
all 21151
all 21152
imp 1265 21086
imp 1258 21154
imp 21153 21155
all 21156
all 21157
all 21158
all 21159
= 1896 1243
imp 21161 92
all 21162
imp 21163 92
imp 21164 92
imp 1240 21165
imp 21166 92
imp 21167 1072
imp 1055 21168
all 21169
all 21170
= 1904 1065
imp 21172 92
all 21173
imp 21174 92
imp 21175 92
imp 1062 21176
imp 21177 92
imp 1265 21178
imp 1258 21179
imp 21171 21180
all 21181
all 21182
all 21183
all 21184
all 21185
spec 1274 1056 5550
spec 21186 733 21187
spec 21160 151 21188
spec 21134 136 21189
spec 21095 1828 21190
spec 21071 20 21191
spec 21044 8 21192
mp 21018 21193 5550
= 6591 2231
imp 21195 92
all 21196
imp 21197 92
= 6752 8
imp 21199 92
all 21200
imp 21201 92
imp 21202 7568
imp 20937 21203
spec 7581 1241 7582
spec 21204 1828 21205
mp 6103 21206 5550
spec 126 1241 5550
mp 21198 21207 21208
mp 20589 21194 21209
mp 1017 21210 5550
mp 5210 21015 21211
= 393 2231
imp 21213 92
all 21214
imp 21215 92
= 2689 2196
imp 21217 92
all 21218
imp 21219 92
* 1318 733
s 21221
= 10 21222
imp 21223 92
all 21224
imp 21225 92
* 0 21222
+ 21227 8
= 1056 21228
imp 21229 92
all 21230
imp 21231 92
imp 21232 92
imp 21226 21233
imp 21234 92
imp 21235 11622
imp 21220 21236
imp 21037 21237
spec 21071 192 21191
spec 21238 0 21239
mp 21018 21240 5550
= 2689 9
imp 21242 92
all 21243
imp 21244 92
imp 7568 21245
spec 199 192 5550
spec 21246 1241 21247
mp 6103 21248 5550
mp 21216 21241 21249
mp 4250 21250 5550
mp 5225 21212 21251
intro 21252
= 137 1598
imp 21254 92
all 21255
imp 21256 92
imp 12426 92
imp 21258 7568
imp 1154 21259
spec 234 20 5550
spec 21260 1241 21261
= 448 9
imp 21263 92
all 21264
imp 21265 92
imp 21266 1154
spec 608 20 5550
spec 21267 1241 21268
mp 20589 21269 5550
mp 21257 21262 21270
mp 20933 21271 5550
mp 6103 21253 21272
mp 6132 5550 21273
intro 21274
* 2231 151
s 21276
= 193 21277
imp 21278 92
all 21279
imp 21280 92
* 0 21277
+ 21282 20
= 733 21283
imp 21284 92
all 21285
imp 21286 92
imp 21287 92
imp 21281 21288
imp 21289 92
+ 1941 8
s 21291
= 316 21292
imp 21293 92
all 21294
imp 21295 92
= 62 7910
imp 21297 92
all 21298
imp 21299 92
= 0 21292
imp 326 21301
imp 21300 21302
all 21303
imp 21304 92
imp 21296 21305
imp 21306 92
s 6752
* 20 21308
= 8 21309
imp 21307 21310
imp 21307 92
imp 21312 4639
imp 21313 92
imp 21311 21314
imp 21315 92
subst 668 20 1241 5550 10336
= 316 5087
imp 21318 92
all 21319
imp 21320 92
= 62 8092
imp 21322 92
all 21323
imp 21324 92
= 0 5087
imp 326 21326
imp 21325 21327
all 21328
imp 21329 92
imp 21321 21330
imp 21331 92
* 20 3908
= 0 21333
imp 21332 21334
imp 21332 92
imp 21336 580
imp 21337 92
imp 21335 21338
imp 21339 92
* 2307 151
s 21341
= 10 21342
imp 21343 92
all 21344
imp 21345 92
* 0 21342
+ 21347 8
= 733 21348
imp 21349 92
all 21350
imp 21351 92
imp 21352 92
imp 21346 21353
imp 21354 92
= 7717 21342
imp 21356 92
all 21357
imp 21358 92
+ 21347 1208
= 733 21360
imp 21361 92
all 21362
imp 21363 92
imp 21364 92
imp 21359 21365
imp 21366 92
* 2378 733
s 21368
= 7840 21369
imp 21370 92
all 21371
imp 21372 92
* 0 21369
+ 21374 1241
= 1056 21375
imp 21376 92
all 21377
imp 21378 92
imp 21379 92
imp 21373 21380
imp 21381 92
= 10 21369
imp 21383 92
all 21384
imp 21385 92
+ 21374 8
= 1056 21387
imp 21388 92
all 21389
imp 21390 92
imp 21391 92
imp 21386 21392
imp 21393 92
= 1208 0
imp 21394 21395
imp 21382 21396
s 1942
* 21398 1056
s 21399
= 193 21400
imp 21401 92
all 21402
imp 21403 92
* 0 21400
+ 21405 20
= 1063 21406
imp 21407 92
all 21408
imp 21409 92
imp 21410 92
imp 21404 21411
imp 21412 92
= 10 21400
imp 21414 92
all 21415
imp 21416 92
+ 21405 8
= 1063 21418
imp 21419 92
all 21420
imp 21421 92
imp 21422 92
imp 21417 21423
imp 21424 92
imp 21425 128
imp 21413 21426
all 21427
spec 10031 1828 10052
spec 21428 1063 21429
spec 21397 0 21430
mp 21367 21431 5550
s 9
* 21433 733
s 21434
= 193 21435
imp 21436 92
all 21437
imp 21438 92
* 0 21435
+ 21440 20
= 1056 21441
imp 21442 92
all 21443
imp 21444 92
imp 21445 92
imp 21439 21446
imp 21447 92
subst 21448 20 1241 5550 5550
mp 21355 21432 21449
* 0 3908
= 1208 21451
imp 21332 21452
imp 21336 21395
imp 21454 92
imp 21453 21455
imp 21456 92
= 7840 21277
imp 21458 92
all 21459
imp 21460 92
+ 21282 1241
= 733 21462
imp 21463 92
all 21464
imp 21465 92
imp 21466 92
imp 21461 21467
imp 21468 92
* 2196 733
s 21470
= 7940 21471
imp 21472 92
all 21473
imp 21474 92
* 0 21471
+ 21476 1598
= 1056 21477
imp 21478 92
all 21479
imp 21480 92
imp 21481 92
imp 21475 21482
imp 21483 92
= 10 21471
imp 21485 92
all 21486
imp 21487 92
+ 21476 8
= 1056 21489
imp 21490 92
all 21491
imp 21492 92
imp 21493 92
imp 21488 21494
imp 21495 92
= 1241 0
imp 21496 21497
imp 21484 21498
* 1942 1056
s 21500
= 193 21501
imp 21502 92
all 21503
imp 21504 92
* 0 21501
+ 21506 20
= 1063 21507
imp 21508 92
all 21509
imp 21510 92
imp 21511 92
imp 21505 21512
imp 21513 92
= 10 21501
imp 21515 92
all 21516
imp 21517 92
+ 21506 8
= 1063 21519
imp 21520 92
all 21521
imp 21522 92
imp 21523 92
imp 21518 21524
imp 21525 92
imp 21526 128
imp 21514 21527
all 21528
spec 10031 1241 10052
spec 21529 1208 21530
spec 21499 8 21531
* 2231 1056
s 21533
= 7840 21534
imp 21535 92
all 21536
imp 21537 92
* 0 21534
+ 21539 1241
= 1063 21540
imp 21541 92
all 21542
imp 21543 92
imp 21544 92
imp 21538 21545
imp 21546 92
= 7940 2231
imp 21548 92
all 21549
imp 21550 92
= 13839 2196
imp 21552 92
all 21553
imp 21554 92
* 2196 1063
s 21556
= 10 21557
imp 21558 92
all 21559
imp 21560 92
* 0 21557
+ 21562 8
= 1208 21563
imp 21564 92
all 21565
imp 21566 92
imp 21567 92
imp 21561 21568
imp 21569 92
imp 21570 21496
imp 21555 21571
spec 21017 1241 5550
spec 21572 1208 21573
spec 110 1828 5550
mp 21551 21574 21575
mp 21547 21576 5550
mp 21469 21532 21577
mp 21290 21578 5550
subst 21457 1208 8 21579 5550
subst 21340 1063 0 21450 21580
subst 21316 1241 20 21317 21581
intro 21582
* 9 733
s 21584
= 545 21585
imp 21586 92
all 21587
imp 21588 92
* 0 21585
+ 21590 136
= 1056 21591
imp 21592 92
all 21593
imp 21594 92
imp 21595 92
imp 21589 21596
imp 21597 92
subst 21598 20 1241 5550 5550
mp 21290 21583 21599
mp 6132 5550 21600
intro 21601
mp 20933 21275 21602
intro 21603
dne 21604
intro 21605
intro 21606
intro 21607
gen 21608
gen 21609
gen 21610
mp 20593 20931 21611
intro 21612
mp 20707 20930 21613
intro 21614
mp 20710 20902 21615
intro 21616
mp 20900 20901 21617
intro 21618
intro 21619
mp 20724 5550 5550
intro 21621
intro 21622
mp 20726 5550 21623
intro 21624
dne 21625
mp 20724 21620 21626
intro 21627
intro 20931
intro 21629
mp 20726 5550 21630
intro 21631
dne 21632
mp 20705 21628 21633
intro 21634
mp 20727 21635 5550
mp 20857 5550 21636
intro 21637
gen 21638
mp 20729 5550 21639
intro 21640
dne 21641
mp 20823 5550 21642
intro 21643
gen 21644
mp 20732 20791 21645
intro 21646
dne 21647
intro 21648
mp 4335 5550 5550
intro 21650
intro 21651
mp 4337 5550 21652
intro 21653
dne 21654
mp 4335 21649 21655
intro 21656
mp 1498 5550 5550
intro 21658
intro 21659
mp 4337 5550 21660
intro 21661
dne 21662
mp 1498 21657 21663
intro 21664
mp 4338 5550 5550
intro 21666
intro 21667
mp 4340 5550 21668
intro 21669
dne 21670
mp 4338 21665 21671
intro 21672
mp 4340 5550 8994
intro 21674
dne 21675
mp 823 21673 21676
intro 21677
mp 4341 21678 5550
mp 20716 5550 21679
intro 21680
gen 21681
mp 4343 5550 21682
intro 21683
dne 21684
mp 20693 5550 21685
intro 21686
gen 21687
mp 4346 5550 21688
intro 21689
dne 21690
intro 21691
intro 21692
gen 21693
gen 21694
gen 21695
gen 21696
mp 4399 20670 21697
intro 21698
= 54 816
imp 21700 92
all 21701
imp 21702 92
imp 21703 92
imp 814 21704
imp 21705 92
= 54 1010
imp 21707 92
all 21708
imp 21709 92
imp 21710 92
imp 1008 21711
imp 21712 92
= 54 4243
imp 21714 92
all 21715
imp 21716 92
imp 21717 92
imp 4241 21718
imp 21719 92
= 316 16118
imp 21721 92
all 21722
imp 21723 92
= 62 1559
imp 21725 92
all 21726
imp 21727 92
= 0 16118
imp 326 21729
imp 21728 21730
all 21731
imp 21732 92
imp 21724 21733
imp 21734 92
* 8 16003
= 0 21736
imp 21735 21737
imp 21735 92
imp 21739 425
imp 21740 92
imp 21738 21741
imp 21742 92
imp 21720 21743
imp 21713 21744
imp 4235 21745
all 21746
all 21747
all 21748
imp 21749 92
imp 21706 21750
imp 21751 92
imp 21752 92
imp 21706 21753
imp 21754 92
imp 21755 92
all 21756
imp 21757 92
spec 4294 54 5550
s 340
= 316 21760
imp 21761 92
all 21762
imp 21763 92
* 0 21760
+ 21765 54
= 54 21766
imp 21767 92
all 21768
imp 21769 92
imp 21770 92
imp 21764 21771
imp 21772 92
* 261 54
s 21774
= 193 21775
imp 21776 92
all 21777
imp 21778 92
* 0 21775
+ 21780 20
= 54 21781
imp 21782 92
all 21783
imp 21784 92
imp 21785 92
imp 21779 21786
imp 21787 92
* 392 54
s 21789
= 10 21790
imp 21791 92
all 21792
imp 21793 92
* 0 21790
+ 21795 8
= 54 21796
imp 21797 92
all 21798
imp 21799 92
imp 21800 92
imp 21794 21801
imp 21802 92
imp 21803 4373
imp 21788 21804
imp 4235 21805
all 21806
all 21807
all 21808
imp 21809 92
imp 21773 21810
imp 21811 92
imp 21812 92
imp 21773 21813
imp 21814 92
spec 21756 54 5550
+ 315 1
= 21817 21760
spec 21762 1 5550
= 21817 0
+ 54 54
= 0 21760
= 21760 0
= 0 21821
= 21821 0
+ 54 1
s 21826
= 21827 217
add0 54
law 21829
refl 21827
law 21831
subst 21828 21826 54 21830 21832
addS 54 1
law 21834
subst 21825 21827 315 21833 21835
refl 21821
law 21837
subst 21824 21821 315 21836 21838
= 21760 217
spec 59 54 5550
refl 21760
law 21842
subst 21840 340 54 21841 21843
subst 21823 315 21821 21839 21844
subst 21822 21760 21821 21845 21843
+ 21821 1
add0 21821
law 21848
= 21817 2
refl 21817
law 21851
subst 21850 315 21821 21839 21852
subst 21820 21847 21821 21849 21853
subst 21820 21821 21760 21846 21854
mp 21818 21819 21855
intro 21856
mp 21764 5550 21857
* 1 21760
+ 21859 54
= 54 21860
spec 21768 1 5550
= 0 21860
= 21860 0
+ 1 54
spec 6 54 5550
+ 0 54
= 21860 21867
= 21859 0
* 1 21821
spec 52 21821 5550
= 21859 51
refl 21859
law 21873
subst 21872 21760 21821 21845 21874
subst 21869 21870 1 21871 21875
refl 21860
law 21877
subst 21868 21859 1 21876 21878
subst 21864 21865 54 21866 21879
subst 21863 21860 54 21880 21878
mp 21861 21862 21881
intro 21882
mp 21770 21858 21883
intro 21884
mp 21773 5550 21885
imp 115 7568
imp 3015 21887
spec 7581 1 7582
spec 21888 20 21889
mp 4235 21890 5550
mp 11428 21891 17904
mp 11782 11783 21892
intro 21893
dne 21894
intro 21895
intro 21896
intro 21897
gen 21898
gen 21899
gen 21900
mp 21809 21886 21901
intro 21902
mp 21812 21886 21903
intro 21904
mp 21815 21816 21905
intro 21906
mp 21758 21759 21907
intro 21908
gen 21909
mp 4297 21699 21910
intro 21911
= 137 54
imp 21913 92
all 21914
imp 21915 92
imp 924 12426
imp 1154 21917
spec 238 20 5550
spec 21918 54 21919
= 545 315
imp 21921 92
all 21922
imp 21923 92
spec 21267 54 21268
= 192 315
= 261 0
imp 21927 7568
spec 134 192 5550
spec 21928 315 21929
= 261 4181
imp 21931 92
all 21932
imp 21933 92
imp 21934 21926
imp 21926 21934
imp 21936 92
imp 21935 21937
spec 4201 192 5550
mp 4217 21939 5550
mp 21935 5550 5550
intro 21941
intro 21942
mp 21938 21940 21943
intro 21944
dne 21945
= 447 4181
imp 21947 92
all 21948
imp 21949 92
+ 217 217
= 261 21951
spec 21948 217 5550
s 802
+ 3672 54
s 21955
= 21956 0
+ 54 4181
+ 54 21958
+ 9 9
= 0 21960
= 21960 0
+ 255 255
+ 12310 12310
= 21964 0
+ 0 255
+ 54 21966
+ 8 12310
+ 54 21968
= 21969 255
+ 8 255
+ 54 11
= 21971 21972
spec 37 0 5550
spec 36 54 21974
spec 21973 0 21975
refl 21967
law 21977
subst 21970 21966 21958 21976 21978
+ 12310 0
= 21980 21972
all 21981
spec 26 54 5550
spec 21982 0 21983
spec 21981 255 21984
subst 21965 21967 21959 21979 21985
+ 255 217
+ 12310 9
= 21988 21980
= 9 0
spec 18 0 5550
spec 17 54 21991
= 0 16218
= 16218 0
s 2
= 16226 217
add0 0
law 21997
refl 21995
law 21999
subst 21996 2 0 21998 22000
addS 0 1
law 22002
subst 21994 21995 217 22001 22003
refl 21867
law 22005
subst 21993 21867 217 22004 22006
subst 21990 21867 255 21992 22007
refl 21987
law 22009
subst 21989 217 255 22008 22010
+ 0 9
= 21960 22012
refl 21951
law 22014
subst 22013 217 255 22008 22015
subst 21962 21987 21963 22011 22016
subst 21962 21963 21959 21986 22017
subst 21961 21951 21959 22018 22015
+ 21958 54
+ 8 8
+ 54 22021
+ 22022 54
= 22023 0
+ 4181 54
+ 54 22025
+ 22021 54
+ 54 22027
= 22028 255
= 22027 0
+ 0 21867
+ 8 16218
= 22032 11
refl 22031
law 22034
subst 22033 21867 255 21992 22035
+ 22021 0
+ 8 11
= 22037 22038
spec 26 0 5550
spec 25 0 22040
spec 22039 54 22041
subst 22030 22031 21966 22036 22042
subst 22030 21966 21958 21976 22043
refl 22026
law 22045
subst 22029 22025 21958 22044 22046
+ 22022 0
+ 54 22037
= 22048 22049
spec 21982 4181 21983
spec 22050 54 22051
subst 22024 22026 21959 22047 22052
s 21958
= 0 22023
+ 21958 1
s 22056
+ 22022 1
s 22058
= 22059 217
add0 21958
law 22061
refl 22057
law 22063
subst 22060 22056 21958 22062 22064
addS 21958 1
law 22066
subst 22024 22057 22054 22065 22067
refl 22020
law 22069
subst 22055 22020 22054 22068 22070
= 21956 217
= 21955 0
= 21955 21867
= 3672 0
* 21821 0
* 21821 8
= 22077 0
+ 58 58
+ 809 809
= 22080 0
+ 0 58
+ 8 809
= 22083 11
refl 22082
law 22085
subst 22084 58 0 16306 22086
+ 0 809
= 22080 22088
refl 22079
law 22090
subst 22089 58 0 16306 22091
subst 22081 22082 4181 22087 22092
= 22076 22079
spec 12314 54 12315
spec 22094 0 22095
subst 22078 22079 4181 22093 22096
= 3672 67
refl 716
law 22099
subst 22098 315 21821 21839 22100
subst 22075 22076 4181 22097 22101
refl 802
law 22103
subst 22074 716 4181 22102 22104
subst 22073 22025 21958 22044 22105
refl 21954
law 22107
subst 22072 802 21958 22106 22108
subst 21957 22054 22020 22071 22109
subst 21957 22020 21959 22053 22110
subst 21957 21959 21951 22019 22111
= 447 217
refl 261
law 22114
subst 22113 136 802 5550 22115
subst 12257 21954 21951 22112 22116
mp 21952 21953 22117
intro 22118
mp 21950 5550 22119
intro 22120
gen 22121
mp 4085 5550 22122
intro 22123
dne 22124
mp 21934 21946 22125
mp 21926 21930 22126
mp 21924 21925 22127
mp 21916 21920 22128
= 316 9
imp 22130 92
all 22131
imp 22132 92
imp 22133 511
spec 608 54 5550
spec 22134 20 22135
= 315 192
= 315 0
imp 22138 420
spec 134 315 5550
spec 22139 192 22140
refl 192
law 22142
subst 4211 192 315 22126 22143
mp 22137 22141 22144
mp 4206 22136 22145
mp 635 22129 22146
mp 4081 5550 22147
intro 22148
mp 4221 12965 22149
intro 22150
intro 22151
intro 22152
gen 22153
gen 22154
gen 22155
mp 4231 21912 22156
intro 22157
= 315 54
imp 22159 92
spec 427 315 12873
spec 4194 0 5550
mp 4190 5550 5550
intro 22163
intro 22164
mp 4193 22162 22165
intro 22166
dne 22167
mp 4185 22168 5550
mp 4189 22161 22169
= 54 315
spec 12879 315 12880
mp 595 5550 5550
intro 22173
intro 22174
mp 605 5550 22175
intro 22176
dne 22177
mp 595 22172 22178
refl 315
law 22180
subst 600 315 54 5550 22181
mp 22171 22179 22182
intro 22183
mp 22160 22170 22184
subst 600 315 0 22185 22181
intro 22186
mp 4196 5550 22187
subst 425 0 315 5550 10059
= 315 21821
= 315 4181
imp 22191 92
spec 22192 54 5550
mp 22190 22193 21839
intro 22194
subst 4185 315 0 22189 22195
intro 22196
mp 4197 22188 22197
intro 22198
intro 22199
gen 22200
mp 4202 22158 22201
intro 22202
= 716 20
imp 22204 92
all 22205
imp 22206 92
spec 22205 0 5550
subst 580 8 4181 5550 11713
subst 22075 4181 8 22209 22102
mp 4186 22208 22210
intro 22211
mp 22207 5550 22212
intro 22213
gen 22214
mp 4184 5550 22215
intro 22216
dne 22217
intro 22218
mp 4190 5550 22219
= 20 4181
imp 22221 92
all 22222
imp 22223 92
spec 22222 0 5550
= 0 3672
subst 22226 716 8 5550 22100
subst 775 716 4181 22102 22227
mp 4182 22225 22228
intro 22229
mp 22224 5550 22230
intro 22231
gen 22232
mp 4188 5550 22233
intro 22234
dne 22235
intro 22236
mp 4191 22220 22237
intro 22238
gen 22239
mp 4195 22203 22240
intro 22241
imp 5210 4166
all 22243
all 22244
imp 511 22245
imp 887 22246
imp 351 22247
all 22248
all 22249
imp 16820 22247
imp 351 5655
all 22252
spec 22253 217 5550
spec 22251 0 22254
mp 16816 22255 16832
gen 22256
intro 22257
all 22251
imp 22249 22259
all 22260
imp 2015 4171
all 22262
ind 22249
mp 22263 22264 16858
= 20 315
imp 22266 92
= 136 716
imp 22268 92
imp 22269 4083
imp 22270 92
all 22271
spec 807 20 5550
* 831 1208
s 22274
= 10 22275
imp 22276 92
all 22277
imp 22278 92
* 0 22275
+ 22280 8
= 1241 22281
imp 22282 92
all 22283
imp 22284 92
imp 22285 92
imp 22279 22286
imp 22287 92
imp 22288 92
all 22289
imp 21033 92
all 22291
imp 22292 92
= 1820 296
imp 22294 92
all 22295
imp 22296 92
imp 22297 92
imp 285 22298
imp 22299 92
imp 22300 92
all 22301
imp 22302 92
all 22303
spec 313 1063 5550
spec 22304 1056 22305
spec 22293 217 22306
imp 3331 3831
all 22308
all 22309
imp 22310 3350
imp 22311 92
imp 22312 92
imp 823 22313
imp 22314 92
imp 22315 92
all 22316
imp 22317 92
imp 22318 92
all 22319
imp 22320 92
imp 22321 92
all 22322
imp 1201 3831
all 22324
all 22325
imp 22326 1295
imp 22327 92
imp 22328 92
imp 823 22329
imp 22330 92
imp 22331 92
all 22332
imp 22333 92
imp 22334 92
all 22335
imp 22336 92
imp 22337 92
all 22338
imp 22339 92
spec 1353 3815 5550
spec 22340 9 22341
imp 4022 92
all 22343
spec 22340 20 22341
imp 1824 3831
all 22346
all 22347
s 758
+ 22349 0
= 22350 1830
imp 22351 92
all 22352
imp 22353 92
+ 1835 758
= 20 22355
imp 22356 92
all 22357
imp 22358 92
imp 22359 92
imp 22354 22360
imp 22361 92
imp 22362 92
imp 22348 22363
imp 22364 92
imp 22365 92
imp 823 22366
imp 22367 92
imp 22368 92
all 22369
imp 22370 92
imp 22371 92
all 22372
imp 22373 92
imp 22348 15318
imp 22375 92
imp 22376 92
imp 823 22377
imp 22378 92
imp 22379 92
all 22380
imp 22381 92
imp 22382 92
all 22383
imp 22384 92
imp 2227 3831
all 22386
all 22387
= 7717 2233
imp 22389 92
all 22390
imp 22391 92
+ 2238 1208
= 20 22393
imp 22394 92
all 22395
imp 22396 92
imp 22397 92
imp 22392 22398
imp 22399 92
imp 22400 92
imp 22388 22401
imp 22402 92
imp 22403 92
imp 823 22404
imp 22405 92
imp 22406 92
all 22407
imp 22408 92
imp 22409 92
all 22410
imp 22411 92
imp 22388 13496
imp 22413 92
imp 22414 92
imp 823 22415
imp 22416 92
imp 22417 92
all 22418
imp 22419 92
imp 22420 92
all 22421
imp 22422 92
= 733 0
imp 22423 22424
imp 22412 22425
imp 2192 3831
all 22427
all 22428
imp 22429 2959
imp 22430 92
imp 22431 92
imp 823 22432
imp 22433 92
imp 22434 92
all 22435
imp 22436 92
imp 22437 92
all 22438
imp 22439 92
imp 22429 15111
imp 22441 92
imp 22442 92
imp 823 22443
imp 22444 92
imp 22445 92
all 22446
imp 22447 92
imp 22448 92
all 22449
imp 22450 92
imp 22451 128
imp 22440 22452
all 22453
imp 3834 1499
imp 22455 92
imp 22456 92
imp 823 22457
imp 22458 92
imp 22459 92
all 22460
imp 22461 92
imp 22462 92
all 22463
imp 22464 92
imp 3845 128
imp 22465 22466
all 22467
all 22468
spec 1515 3815 5550
spec 22469 1056 22470
spec 22454 151 22471
spec 22426 62 22472
mp 22385 22473 5550
imp 1055 3831
all 22475
all 22476
s 12626
+ 22478 0
= 22479 3413
imp 22480 92
all 22481
imp 22482 92
+ 3418 12626
= 20 22484
imp 22485 92
all 22486
imp 22487 92
imp 22488 92
imp 22483 22489
imp 22490 92
imp 22491 92
imp 22477 22492
imp 22493 92
imp 22494 92
imp 823 22495
imp 22496 92
imp 22497 92
all 22498
imp 22499 92
imp 22500 92
all 22501
imp 22502 92
+ 261 136
+ 447 151
= 22505 0
refl 1056
law 22507
subst 14762 1056 3740 5550 22508
+ 136 136
+ 54 22510
= 0 3972
= 3972 0
+ 22510 54
+ 151 151
+ 22515 54
= 22516 0
+ 136 12230
spec 16207 136 16213
+ 136 12258
+ 151 3546
= 22521 152
refl 22520
law 22523
subst 22522 12258 12230 12262 22524
+ 22515 0
+ 151 152
= 22526 22527
= 19736 16208
all 22529
spec 26 136 5550
spec 22530 136 22531
spec 22528 54 22532
subst 22517 22520 22518 22525 22533
subst 22517 22518 22511 22519 22534
= 3972 21867
= 3971 0
* 21821 136
* 21821 151
= 22539 0
+ 5181 5181
+ 5465 5465
= 22542 0
+ 136 5181
+ 151 5465
= 22545 152
spec 59 136 5550
refl 22544
law 22548
subst 22546 5181 136 22547 22549
+ 0 5465
= 22542 22551
refl 22541
law 22553
subst 22552 5181 136 22547 22554
subst 22543 22544 22510 22550 22555
spec 22094 136 22095
subst 22540 22541 22510 22556 22557
= 3971 10521
refl 3739
law 22560
subst 22559 315 21821 21839 22561
subst 22537 22538 22510 22558 22562
refl 3740
law 22564
subst 22536 3739 22510 22563 22565
subst 22513 22514 22511 22535 22566
subst 22512 3740 22511 22567 22565
+ 12230 136
+ 11128 0
= 22570 16206
spec 21982 136 21983
spec 22571 136 22572
= 22505 12259
refl 22504
law 22575
subst 22574 261 12230 12279 22576
subst 22506 22569 22511 22573 22577
subst 22506 22511 3740 22568 22578
subst 22506 3740 1056 22509 22579
+ 1828 1241
= 193 22581
imp 22582 92
all 22583
imp 22584 92
imp 22585 3831
all 22586
all 22587
+ 1658 1063
s 22589
* 22590 8
s 22591
= 1557 22592
imp 22593 92
all 22594
imp 22595 92
* 0 22592
+ 22597 1555
= 20 22598
imp 22599 92
all 22600
imp 22601 92
imp 22602 92
imp 22596 22603
imp 22604 92
imp 22605 92
imp 22588 22606
imp 22607 92
imp 22608 92
imp 823 22609
imp 22610 92
imp 22611 92
all 22612
imp 22613 92
imp 22614 92
all 22615
imp 22616 92
imp 5643 22617
+ 2231 1056
= 193 22619
imp 22620 92
all 22621
imp 22622 92
imp 22623 3831
all 22624
all 22625
s 6391
+ 22627 0
+ 1623 151
s 22629
* 22630 8
s 22631
= 22628 22632
imp 22633 92
all 22634
imp 22635 92
* 0 22632
+ 22637 6391
= 20 22638
imp 22639 92
all 22640
imp 22641 92
imp 22642 92
imp 22636 22643
imp 22644 92
imp 22645 92
imp 22626 22646
imp 22647 92
imp 22648 92
imp 823 22649
imp 22650 92
imp 22651 92
all 22652
imp 22653 92
imp 22654 92
all 22655
imp 22656 92
imp 22337 22657
all 22658
= 193 1623
imp 22660 92
all 22661
imp 22662 92
imp 22663 3831
all 22664
all 22665
imp 20682 92
imp 22666 22667
imp 22668 92
imp 22669 92
imp 823 22670
imp 22671 92
imp 22672 92
all 22673
imp 22674 92
imp 22675 92
all 22676
imp 22677 92
imp 20720 3831
all 22679
all 22680
imp 20585 92
imp 22681 22682
imp 22683 92
imp 22684 92
imp 823 22685
imp 22686 92
imp 22687 92
all 22688
imp 22689 92
imp 22690 92
all 22691
imp 22692 92
+ 2196 1056
= 193 22694
imp 22695 92
all 22696
imp 22697 92
imp 22698 3831
all 22699
all 22700
+ 1828 151
s 22702
* 22703 8
s 22704
= 1557 22705
imp 22706 92
all 22707
imp 22708 92
* 0 22705
+ 22710 1555
= 20 22711
imp 22712 92
all 22713
imp 22714 92
imp 22715 92
imp 22709 22716
imp 22717 92
imp 22718 92
imp 22701 22719
imp 22720 92
imp 22721 92
imp 823 22722
imp 22723 92
imp 22724 92
all 22725
imp 22726 92
imp 22727 92
all 22728
imp 22729 92
imp 22337 22730
all 22731
all 22732
imp 22693 22733
imp 1551 3831
all 22735
all 22736
imp 22737 1575
imp 22738 92
imp 22739 92
imp 823 22740
imp 22741 92
imp 22742 92
all 22743
imp 22744 92
imp 22745 92
all 22746
imp 22747 92
imp 22337 22748
all 22749
all 22750
imp 22337 22751
all 22752
spec 1592 3815 5550
spec 22753 261 22754
spec 22734 8 22755
mp 22678 22756 5550
spec 22659 136 22757
spec 22618 0 22758
mp 4022 22759 5550
subst 22503 22504 1056 22580 22760
mp 22374 22474 22761
subst 4895 151 62 22762 8560
s 172
+ 22764 0
= 22765 72
imp 22766 92
all 22767
imp 22768 92
= 2910 22764
imp 22770 92
all 22771
imp 22772 92
= 1882 457
imp 22774 92
all 22775
imp 22776 92
= 458 8
imp 22778 92
all 22779
imp 22780 92
imp 22781 14193
imp 22777 22782
spec 14490 958 14491
spec 22783 62 22784
= 1889 172
imp 22786 92
all 22787
imp 22788 92
spec 14498 73 14499
* 3993 1598
s 22791
= 2910 22792
imp 22793 92
all 22794
imp 22795 92
* 0 22792
+ 22797 1056
= 1820 22798
imp 22799 92
all 22800
imp 22801 92
imp 22802 92
imp 22796 22803
imp 22804 92
* 1318 1598
s 22806
= 545 22807
imp 22808 92
all 22809
imp 22810 92
* 0 22807
+ 22812 136
= 1820 22813
imp 22814 92
all 22815
imp 22816 92
imp 22817 92
imp 22811 22818
imp 22819 92
= 3973 1241
imp 22821 92
all 22822
imp 22823 92
= 3851 1933
imp 22825 92
all 22826
imp 22827 92
* 734 1896
s 22829
= 545 22830
imp 22831 92
all 22832
imp 22833 92
* 0 22830
+ 22835 136
= 6234 22836
imp 22837 92
all 22838
imp 22839 92
imp 22840 92
imp 22834 22841
imp 22842 92
* 3871 1896
s 22844
= 193 22845
imp 22846 92
all 22847
imp 22848 92
* 0 22845
+ 22850 20
= 6234 22851
imp 22852 92
all 22853
imp 22854 92
imp 22855 92
imp 22849 22856
imp 22857 92
imp 22858 3961
imp 22843 22859
imp 2186 22860
imp 22828 22861
all 22862
all 22863
all 22864
all 22865
all 22866
= 3851 1896
imp 22868 92
all 22869
imp 22870 92
* 734 6234
s 22872
= 545 22873
imp 22874 92
all 22875
imp 22876 92
* 0 22873
+ 22878 136
= 6432 22879
imp 22880 92
all 22881
imp 22882 92
imp 22883 92
imp 22877 22884
imp 22885 92
* 3871 6234
s 22887
= 193 22888
imp 22889 92
all 22890
imp 22891 92
* 0 22888
+ 22893 20
= 6432 22894
imp 22895 92
all 22896
imp 22897 92
imp 22898 92
imp 22892 22899
imp 22900 92
imp 22901 3961
imp 22886 22902
imp 2186 22903
imp 22871 22904
all 22905
all 22906
all 22907
all 22908
all 22909
+ 5722 54
+ 22911 0
= 22912 1598
imp 22913 92
all 22914
imp 22915 92
* 2363 1820
s 22917
= 448 22918
imp 22919 92
all 22920
imp 22921 92
* 0 22918
+ 22923 151
= 1941 22924
imp 22925 92
all 22926
imp 22927 92
imp 22928 92
imp 22922 22929
imp 22930 92
s 22911
* 22932 1820
s 22933
= 1882 22934
imp 22935 92
all 22936
imp 22937 92
* 0 22934
+ 22939 1063
= 1941 22940
imp 22941 92
all 22942
imp 22943 92
imp 22944 92
imp 22938 22945
imp 22946 92
= 6375 768
imp 22948 92
all 22949
imp 22950 92
imp 5643 22951
imp 22947 22952
imp 22931 22953
imp 22916 22954
imp 22910 22955
= 3851 6234
imp 22957 92
all 22958
imp 22959 92
= 545 7476
imp 22961 92
all 22962
imp 22963 92
+ 7481 136
= 6598 22965
imp 22966 92
all 22967
imp 22968 92
imp 22969 92
imp 22964 22970
imp 22971 92
* 3871 6432
s 22973
= 193 22974
imp 22975 92
all 22976
imp 22977 92
* 0 22974
+ 22979 20
= 6598 22980
imp 22981 92
all 22982
imp 22983 92
imp 22984 92
imp 22978 22985
imp 22986 92
imp 22987 3961
imp 22972 22988
imp 2186 22989
imp 22960 22990
all 22991
all 22992
all 22993
all 22994
all 22995
+ 3753 0
= 22997 1820
imp 22998 92
all 22999
imp 23000 92
* 10903 1941
s 23002
= 1622 23003
imp 23004 92
all 23005
imp 23006 92
* 0 23003
+ 23008 733
= 1904 23009
imp 23010 92
all 23011
imp 23012 92
imp 23013 92
imp 23007 23014
imp 23015 92
s 3753
* 23017 1941
s 23018
= 193 23019
imp 23020 92
all 23021
imp 23022 92
* 0 23019
+ 23024 20
= 1904 23025
imp 23026 92
all 23027
imp 23028 92
imp 23029 92
imp 23023 23030
imp 23031 92
imp 1602 3831
all 23033
all 23034
imp 23035 13727
imp 23036 92
imp 23037 92
imp 823 23038
imp 23039 92
imp 23040 92
all 23041
imp 23042 92
imp 23043 92
all 23044
imp 23045 92
= 28 4534
imp 23047 92
all 23048
imp 23049 92
imp 23046 23050
imp 23032 23051
imp 23016 23052
imp 23001 23053
imp 22996 23054
all 23055
= 3851 6432
imp 23057 92
all 23058
imp 23059 92
= 545 8736
imp 23061 92
all 23062
imp 23063 92
+ 8741 136
= 6759 23065
imp 23066 92
all 23067
imp 23068 92
imp 23069 92
imp 23064 23070
imp 23071 92
* 3871 6598
s 23073
= 193 23074
imp 23075 92
all 23076
imp 23077 92
* 0 23074
+ 23079 20
= 6759 23080
imp 23081 92
all 23082
imp 23083 92
imp 23084 92
imp 23078 23085
imp 23086 92
imp 23087 3961
imp 23072 23088
imp 2186 23089
imp 23060 23090
all 23091
all 23092
all 23093
all 23094
all 23095
+ 9130 54
+ 23097 0
= 23098 1941
imp 23099 92
all 23100
imp 23101 92
* 10960 1904
s 23103
= 545 23104
imp 23105 92
all 23106
imp 23107 92
* 0 23104
+ 23109 136
= 1933 23110
imp 23111 92
all 23112
imp 23113 92
imp 23114 92
imp 23108 23115
imp 23116 92
s 23097
* 23118 1904
s 23119
= 193 23120
imp 23121 92
all 23122
imp 23123 92
* 0 23120
+ 23125 20
= 1933 23126
imp 23127 92
all 23128
imp 23129 92
imp 23130 92
imp 23124 23131
imp 23132 92
imp 22348 13820
imp 23134 92
imp 23135 92
imp 823 23136
imp 23137 92
imp 23138 92
all 23139
imp 23140 92
imp 23141 92
all 23142
imp 23143 92
imp 23144 3960
imp 23133 23145
imp 23117 23146
imp 23102 23147
imp 23096 23148
all 23149
all 23150
= 3851 6598
imp 23152 92
all 23153
imp 23154 92
* 734 6759
s 23156
= 545 23157
imp 23158 92
all 23159
imp 23160 92
* 0 23157
+ 23162 136
= 6908 23163
imp 23164 92
all 23165
imp 23166 92
imp 23167 92
imp 23161 23168
imp 23169 92
* 3871 6759
s 23171
= 193 23172
imp 23173 92
all 23174
imp 23175 92
* 0 23172
+ 23177 20
= 6908 23178
imp 23179 92
all 23180
imp 23181 92
imp 23182 92
imp 23176 23183
imp 23184 92
imp 23185 3961
imp 23170 23186
imp 2186 23187
imp 23155 23188
all 23189
all 23190
all 23191
all 23192
all 23193
= 3973 1904
imp 23195 92
all 23196
imp 23197 92
* 1318 1933
s 23199
= 545 23200
imp 23201 92
all 23202
imp 23203 92
* 0 23200
+ 23205 136
= 1896 23206
imp 23207 92
all 23208
imp 23209 92
imp 23210 92
imp 23204 23211
imp 23212 92
* 3993 1933
s 23214
= 193 23215
imp 23216 92
all 23217
imp 23218 92
* 0 23215
+ 23220 20
= 1896 23221
imp 23222 92
all 23223
imp 23224 92
imp 23225 92
imp 23219 23226
imp 23227 92
imp 23228 4023
imp 23213 23229
imp 23198 23230
imp 23194 23231
all 23232
all 23233
all 23234
* 734 6908
s 23236
= 545 23237
imp 23238 92
all 23239
imp 23240 92
* 0 23237
+ 23242 136
= 7057 23243
imp 23244 92
all 23245
imp 23246 92
imp 23247 92
imp 23241 23248
imp 23249 92
* 3871 6908
s 23251
= 193 23252
imp 23253 92
all 23254
imp 23255 92
* 0 23252
+ 23257 20
= 7057 23258
imp 23259 92
all 23260
imp 23261 92
imp 23262 92
imp 23256 23263
imp 23264 92
imp 23265 3961
imp 23250 23266
imp 2186 23267
imp 3855 23268
all 23269
all 23270
all 23271
all 23272
all 23273
* 1318 1896
s 23275
= 545 23276
imp 23277 92
all 23278
imp 23279 92
* 0 23276
+ 23281 136
= 6234 23282
imp 23283 92
all 23284
imp 23285 92
imp 23286 92
imp 23280 23287
imp 23288 92
* 3993 1896
s 23290
= 193 23291
imp 23292 92
all 23293
imp 23294 92
* 0 23291
+ 23296 20
= 6234 23297
imp 23298 92
all 23299
imp 23300 92
imp 23301 92
imp 23295 23302
imp 23303 92
imp 23304 4023
imp 23289 23305
imp 3977 23306
imp 23274 23307
all 23308
all 23309
all 23310
all 23311
= 8254 3863
imp 23313 92
all 23314
imp 23315 92
imp 23316 92
imp 3861 23317
imp 23318 92
= 8254 3879
imp 23320 92
all 23321
imp 23322 92
imp 23323 92
imp 3877 23324
imp 23325 92
imp 23326 3961
imp 23319 23327
imp 2186 23328
imp 3855 23329
all 23330
all 23331
all 23332
all 23333
all 23334
= 6432 3985
imp 23336 92
all 23337
imp 23338 92
imp 23339 92
imp 3983 23340
imp 23341 92
= 6432 4001
imp 23343 92
all 23344
imp 23345 92
imp 23346 92
imp 3999 23347
imp 23348 92
imp 23349 4023
imp 23342 23350
imp 3977 23351
imp 23335 23352
all 23353
all 23354
all 23355
all 23356
all 23357
spec 4033 1598 5550
spec 23358 1241 23359
spec 23312 1208 23360
spec 23235 136 23361
spec 23151 20 23362
spec 23056 733 23363
spec 22956 0 23364
mp 22867 23365 5550
subst 6412 1056 3740 5550 5550
mp 22824 23366 23367
mp 22820 23368 5550
* 9 1820
s 23370
= 1882 23371
imp 23372 92
all 23373
imp 23374 92
* 0 23371
+ 23376 1063
= 1941 23377
imp 23378 92
all 23379
imp 23380 92
imp 23381 92
imp 23375 23382
imp 23383 92
subst 23384 1056 3740 5550 5550
mp 22805 23369 23385
mp 4022 23386 5550
mp 22789 22790 23387
mp 22773 22785 23388
s 6362
+ 23390 0
= 23391 768
imp 23392 92
all 23393
imp 23394 92
imp 132 23395
imp 456 23396
imp 2181 23397
all 23398
= 2910 136
imp 23400 92
all 23401
imp 23402 92
s 14899
+ 23404 0
= 23405 172
imp 23406 92
all 23407
imp 23408 92
imp 132 23409
imp 456 23410
imp 23403 23411
all 23412
all 23413
spec 468 20 5550
spec 23414 8 23415
spec 23399 0 23416
spec 465 0 23417
imp 22693 7568
imp 22931 23419
= 193 23003
imp 23421 92
all 23422
imp 23423 92
+ 23008 20
= 1904 23425
imp 23426 92
all 23427
imp 23428 92
imp 23429 92
imp 23424 23430
imp 23431 92
imp 20752 3831
all 23433
all 23434
imp 20748 92
imp 23435 23436
imp 23437 92
imp 23438 92
imp 823 23439
imp 23440 92
imp 23441 92
all 23442
imp 23443 92
imp 23444 92
all 23445
imp 23446 92
imp 23447 210
imp 23432 23448
all 23449
= 255 447
imp 23451 92
all 23452
imp 23453 92
= 448 1241
imp 23455 92
all 23456
imp 23457 92
= 2689 1063
imp 23459 92
all 23460
imp 23461 92
= 10 1208
imp 23463 92
all 23464
imp 23465 92
* 261 1904
s 23467
= 193 23468
imp 23469 92
all 23470
imp 23471 92
* 0 23468
+ 23473 20
= 1933 23474
imp 23475 92
all 23476
imp 23477 92
imp 23478 92
imp 23472 23479
imp 23480 92
imp 23481 4166
all 23482
all 23483
imp 511 23484
imp 6412 23485
imp 23466 23486
spec 23487 261 5550
= 2364 8
imp 23489 92
all 23490
imp 23491 92
+ 447 54
+ 23493 0
= 23494 22505
imp 23495 92
all 23496
imp 23497 92
= 2689 23493
imp 23499 92
all 23500
imp 23501 92
+ 734 54
= 2364 23503
imp 23504 92
all 23505
imp 23506 92
+ 23503 0
= 23508 8
imp 23509 92
all 23510
imp 23511 92
imp 23512 23492
imp 23507 23513
+ 10903 0
= 23515 20
imp 23516 92
all 23517
imp 23518 92
= 23515 8
imp 23520 92
all 23521
imp 23522 92
imp 132 23523
imp 23519 23524
all 23525
+ 261 54
spec 149 392 5550
spec 23526 23527 23528
spec 23514 22504 23529
= 392 23527
= 1318 0
imp 23532 23492
spec 134 392 5550
spec 23533 23527 23534
+ 54 12230
= 0 23493
= 23493 0
+ 12230 54
+ 11128 54
= 23540 0
+ 54 12258
+ 54 3546
= 23543 255
refl 23542
law 23545
subst 23544 12258 12230 12262 23546
spec 22571 54 22572
subst 23541 23542 23536 23547 23548
= 23493 21867
refl 23527
law 23551
subst 23550 261 12230 12279 23552
subst 23538 23539 23536 23549 23553
subst 23537 23527 23536 23554 23552
s 12230
= 0 23540
+ 12230 1
s 23558
+ 11128 1
s 23560
= 23561 217
add0 12230
law 23563
refl 23559
law 23565
subst 23562 23558 12230 23564 23566
addS 12230 1
law 23568
subst 23541 23559 23556 23567 23569
refl 23539
law 23571
subst 23557 23539 23556 23570 23572
= 1318 217
refl 392
law 23575
subst 23574 261 12230 12279 23576
subst 23532 23556 23539 23573 23577
subst 23532 23539 23536 23549 23578
subst 23532 23536 23527 23555 23579
mp 23531 23535 23580
mp 23502 23530 23581
+ 22505 0
= 23583 22505
imp 23584 92
all 23585
imp 23586 92
+ 734 733
= 23508 23588
imp 23589 92
all 23590
imp 23591 92
+ 23588 0
= 23593 8
imp 23594 92
all 23595
imp 23596 92
imp 23597 23512
imp 23592 23598
+ 1307 54
+ 23600 0
= 23601 20
imp 23602 92
all 23603
imp 23604 92
= 23601 8
imp 23606 92
all 23607
imp 23608 92
imp 132 23609
imp 23605 23610
all 23611
spec 149 23527 5550
spec 23612 22504 23613
spec 23599 22504 23614
= 448 447
imp 23616 92
all 23617
imp 23618 92
= 1622 734
imp 23620 92
all 23621
imp 23622 92
+ 734 8
= 23508 23624
imp 23625 92
all 23626
imp 23627 92
imp 511 23628
imp 23623 23629
= 2910 1307
imp 23631 92
all 23632
imp 23633 92
+ 1307 20
+ 23635 0
+ 1307 8
= 23636 23637
imp 23638 92
all 23639
imp 23640 92
imp 132 23641
imp 23634 23642
all 23643
= 1882 136
imp 23645 92
all 23646
imp 23647 92
+ 1658 20
+ 23649 0
= 23650 159
imp 23651 92
all 23652
imp 23653 92
imp 132 23654
imp 23648 23655
all 23656
all 23657
spec 168 261 5550
spec 23658 261 23659
spec 23644 54 23660
spec 23630 136 23661
spec 110 261 5550
mp 23619 23662 23663
imp 14104 92
spec 13479 136 13480
spec 115 136 5550
mp 3020 23666 23667
= 1056 54
* 315 1
+ 23670 54
= 23671 0
= 23671 21867
= 23670 0
* 21821 1
mul0 21821
law 23676
= 23670 13522
refl 23670
law 23679
subst 23678 315 21821 21839 23680
subst 23674 23675 1 23677 23681
refl 23671
law 23683
subst 23673 23670 1 23682 23684
subst 23672 21865 54 21866 23685
= 3972 802
subst 23687 136 1 5550 22565
subst 22513 23671 54 23686 23688
subst 10009 3740 54 23689 5550
mp 23669 5550 23690
intro 23691
subst 215 1 136 5550 14056
mp 4638 23692 23693
intro 23694
mp 23665 23668 23695
mp 920 23664 23696
mp 23498 23615 23697
= 22504 22504
imp 22506 23597
spec 134 22504 5550
spec 23700 22504 23701
mp 23699 23702 22576
mp 23587 23698 23703
mp 23498 23582 23704
subst 23492 22504 1056 22580 23705
mp 23462 23488 23706
= 6375 1241
imp 23708 92
all 23709
imp 23710 92
imp 13412 7578
imp 6017 23712
= 2910 20
imp 23714 92
all 23715
imp 23716 92
imp 132 10454
imp 23717 23718
all 23719
spec 149 261 5550
spec 23720 1056 23721
spec 23713 1208 23722
= 448 1318
imp 23724 92
all 23725
imp 23726 92
= 1622 2363
imp 23728 92
all 23729
imp 23730 92
imp 23492 7578
imp 23731 23732
spec 23720 392 23721
spec 23733 1056 23734
spec 126 261 5550
mp 23727 23735 23736
mp 23462 23737 23706
mp 5980 23723 23738
mp 23711 23739 5550
mp 23458 23707 23740
spec 259 136 5550
mp 23454 23741 23742
spec 23450 20 23743
spec 23420 8 23744
mp 22820 23745 5550
mp 22678 23746 5550
mp 2451 23418 23747
imp 5643 511
imp 22337 511
all 23750
= 255 3815
imp 23752 92
all 23753
imp 23754 92
spec 3477 3815 5550
spec 259 3710 5550
mp 23755 23756 23757
spec 23751 136 23758
spec 23749 0 23759
mp 4022 23760 5550
mp 511 23748 23761
mp 110 23762 16924
mp 22769 23389 23763
subst 14193 62 151 22763 23764
mp 2914 5550 23765
intro 23766
gen 23767
mp 22344 22345 23768
intro 23769
dne 23770
mp 2181 5550 23771
intro 23772
gen 23773
mp 22323 22342 23774
intro 23775
dne 23776
mp 452 5550 23777
intro 23778
gen 23779
mp 22290 22307 23780
intro 23781
dne 23782
intro 23783
mp 22269 5550 5550
mp 4083 23784 23785
mp 2451 5550 23786
intro 23787
spec 610 0 5550
= 3672 716
subst 23790 0 1 5550 22100
subst 22075 23670 1 23682 23791
subst 10324 716 1 23792 5550
mp 4638 14111 23793
intro 23794
mp 215 23795 16919
intro 23796
mp 12582 16901 23797
mp 511 23789 23798
+ 4050 54
s 23800
* 23801 1241
s 23802
= 10 23803
imp 23804 92
all 23805
imp 23806 92
* 0 23803
+ 23808 8
= 1598 23809
imp 23810 92
all 23811
imp 23812 92
imp 23813 92
imp 23807 23814
imp 23815 92
imp 23816 92
all 23817
imp 21063 92
all 23819
imp 23820 92
= 1941 296
imp 23822 92
all 23823
imp 23824 92
imp 23825 92
imp 285 23826
imp 23827 92
imp 23828 92
all 23829
imp 23830 92
all 23831
spec 313 1208 5550
spec 23832 1063 23833
spec 23821 802 23834
= 193 23097
imp 23836 92
all 23837
imp 23838 92
imp 23839 3831
all 23840
all 23841
* 22932 8
s 23843
= 545 23844
imp 23845 92
all 23846
imp 23847 92
* 0 23844
+ 23849 136
= 20 23850
imp 23851 92
all 23852
imp 23853 92
imp 23854 92
imp 23848 23855
imp 23856 92
imp 23857 92
imp 23842 23858
imp 23859 92
imp 23860 92
imp 823 23861
imp 23862 92
imp 23863 92
all 23864
imp 23865 92
imp 23866 92
all 23867
imp 23868 92
imp 23869 92
all 23870
spec 22340 21955 22341
s 3741
* 23873 1598
s 23874
= 2910 23875
imp 23876 92
all 23877
imp 23878 92
* 0 23875
+ 23880 1056
= 1820 23881
imp 23882 92
all 23883
imp 23884 92
imp 23885 92
imp 23879 23886
imp 23887 92
* 3741 1598
s 23889
= 193 23890
imp 23891 92
all 23892
imp 23893 92
* 0 23890
+ 23895 20
= 1820 23896
imp 23897 92
all 23898
imp 23899 92
imp 23900 92
imp 23894 23901
imp 23902 92
= 3740 802
imp 23904 92
all 23905
imp 23906 92
= 23800 54
imp 23908 92
= 3742 1241
imp 23910 92
all 23911
imp 23912 92
+ 3993 0
= 23914 1598
imp 23915 92
all 23916
imp 23917 92
= 3740 54
imp 23919 92
imp 23687 92
all 23921
imp 23922 92
* 3993 1820
s 23924
= 545 23925
imp 23926 92
all 23927
imp 23928 92
* 0 23925
+ 23930 136
= 1941 23931
imp 23932 92
all 23933
imp 23934 92
imp 23935 92
imp 23929 23936
imp 23937 92
s 3993
* 23939 1820
s 23940
= 10 23941
imp 23942 92
all 23943
imp 23944 92
* 0 23941
+ 23946 8
= 1941 23947
imp 23948 92
all 23949
imp 23950 92
imp 23951 92
imp 23945 23952
imp 23953 92
imp 23954 580
imp 23938 23955
imp 23923 23956
imp 23920 23957
imp 23918 23958
+ 22932 0
= 23960 1820
imp 23961 92
all 23962
imp 23963 92
= 3972 54
imp 23965 92
= 22911 802
imp 23967 92
all 23968
imp 23969 92
* 22932 1941
s 23971
= 193 23972
imp 23973 92
all 23974
imp 23975 92
* 0 23972
+ 23977 20
= 1904 23978
imp 23979 92
all 23980
imp 23981 92
imp 23982 92
imp 23976 23983
imp 23984 92
s 22932
* 23986 1941
s 23987
= 10 23988
imp 23989 92
all 23990
imp 23991 92
* 0 23988
+ 23993 8
= 1904 23994
imp 23995 92
all 23996
imp 23997 92
imp 23998 92
imp 23992 23999
imp 24000 92
imp 24001 425
imp 23985 24002
imp 23970 24003
imp 23966 24004
imp 23964 24005
all 24006
* 392 1904
s 24008
= 10 24009
imp 24010 92
all 24011
imp 24012 92
* 0 24009
+ 24014 8
= 1933 24015
imp 24016 92
all 24017
imp 24018 92
imp 24019 92
imp 24013 24020
imp 24021 92
imp 24022 425
imp 23481 24023
imp 4086 24024
imp 4082 24025
imp 7781 24026
all 24027
all 24028
spec 24029 23800 5550
spec 24007 8 24030
spec 23959 733 24031
= 3742 1063
imp 24033 92
all 24034
imp 24035 92
= 23914 1208
imp 24037 92
all 24038
imp 24039 92
= 23914 8
imp 24041 92
all 24042
imp 24043 92
imp 13412 24044
imp 24040 24045
= 23960 20
imp 24047 92
all 24048
imp 24049 92
= 23960 8
imp 24051 92
all 24052
imp 24053 92
imp 132 24054
imp 24050 24055
all 24056
spec 149 23801 5550
spec 24057 1056 24058
spec 24046 1208 24059
* 315 192
* 315 261
= 24062 0
+ 20 20
+ 54 24064
+ 54 24065
= 0 3741
= 3741 0
+ 24065 54
+ 22511 54
= 24070 0
+ 24064 54
+ 54 24072
+ 54 22514
= 24074 255
= 22514 0
+ 20 16196
spec 16324 20 16330
+ 20 16222
= 22520 137
spec 19263 54 19264
refl 24079
law 24082
subst 24080 16222 16196 24081 24083
+ 22510 0
+ 136 137
= 24085 24086
spec 16342 20 16343
spec 24087 54 24088
subst 24076 24079 24077 24084 24089
subst 24076 24077 24065 24078 24090
refl 24073
law 24092
subst 24075 24072 24065 24091 24093
+ 22511 0
+ 54 24085
= 24095 24096
spec 21982 24064 21983
spec 24097 54 24098
subst 24071 24073 24066 24094 24099
s 24065
= 0 24070
+ 24065 1
s 24103
+ 22511 1
s 24105
= 24106 217
add0 24065
law 24108
refl 24104
law 24110
subst 24107 24103 24065 24109 24111
addS 24065 1
law 24113
subst 24071 24104 24101 24112 24114
refl 24069
law 24116
subst 24102 24069 24101 24115 24117
= 3741 217
= 3740 0
= 3740 21867
= 3739 0
* 21821 20
= 22538 0
+ 4035 4035
= 22541 0
+ 20 4035
= 22544 137
refl 24127
law 24129
subst 24128 4035 20 12302 24130
+ 0 5181
= 22541 24132
refl 24125
law 24134
subst 24133 4035 20 12302 24135
subst 24126 24127 24064 24131 24136
spec 22094 20 22095
subst 24124 24125 24064 24137 24138
= 3739 1475
refl 4050
law 24141
subst 24140 315 21821 21839 24142
subst 24122 24123 24064 24139 24143
refl 23800
law 24145
subst 24121 4050 24064 24144 24146
subst 24120 24072 24065 24091 24147
refl 23801
law 24149
subst 24119 23800 24065 24148 24150
subst 24068 24101 24069 24118 24151
subst 24068 24069 24066 24100 24152
subst 24067 23801 24066 24153 24150
* 21821 16196
* 21821 12230
= 24156 0
+ 16196 16196
+ 12230 12230
= 24159 0
+ 54 24077
+ 54 22518
= 24162 255
refl 24161
law 24164
subst 24163 24077 24065 24078 24165
+ 12230 0
= 24167 16323
spec 21982 20 21983
spec 24168 16196 24169
subst 24160 24161 24066 24166 24170
* 54 16196
+ 24172 24172
* 54 12230
+ 24174 24174
= 24175 0
+ 16196 24172
+ 12230 24174
= 24178 24167
= 24174 0
+ 340 4035
+ 340 5181
= 24182 0
+ 54 4035
+ 54 5181
= 24185 255
refl 24184
law 24187
subst 24186 4035 20 12302 24188
= 24182 24132
refl 24181
law 24191
subst 24190 340 54 21841 24192
subst 24183 24184 16196 24189 24193
* 54 255
+ 340 58
= 24195 24196
* 54 11
+ 809 58
= 24198 24199
all 24200
spec 77 54 5550
spec 24201 54 24202
spec 24197 20 24203
subst 24180 24181 16196 24194 24204
refl 24177
law 24206
subst 24179 24172 16196 24205 24207
+ 0 24174
= 24175 24209
refl 24173
law 24211
subst 24210 24172 16196 24205 24212
subst 24176 24177 24158 24208 24213
spec 22094 16196 22095
subst 24157 24173 24158 24214 24215
subst 24157 24158 24066 24171 24216
* 21821 192
* 21821 261
= 24219 22076
= 0 12258
= 12258 0
= 12266 217
refl 16227
law 24224
subst 24223 15958 20 15960 24225
addS 20 1
law 24227
subst 24222 16227 192 24226 24228
refl 16222
law 24230
subst 24221 16222 192 24229 24231
subst 21927 16222 16196 24081 24232
refl 24218
law 24234
subst 24220 192 16196 24233 24235
* 0 261
= 24062 24237
refl 24061
law 24239
subst 24238 315 21821 21839 24240
subst 24063 24218 24155 24236 24241
subst 24063 24155 24066 24217 24242
subst 24063 24066 23801 24154 24243
= 3971 716
subst 24245 136 192 5550 22561
subst 22537 24061 23801 24244 24246
subst 10009 3739 23801 24247 5550
subst 14762 1056 23801 24248 22508
spec 110 23801 5550
subst 24044 23801 1056 24249 24250
mp 24036 24060 24251
mp 23711 24252 5550
mp 23913 24032 24253
= 1056 315
subst 24119 23800 54 5550 24150
subst 24068 315 315 22181 24256
subst 10009 23801 315 24257 24248
mp 24255 5550 24258
intro 24259
mp 23909 24254 24260
= 23800 23800
spec 23905 20 5550
mp 24262 24263 24146
intro 24264
mp 23907 24261 24265
mp 23903 24266 5550
subst 23384 1056 23801 24248 5550
mp 23888 24267 24268
refl 733
law 24270
subst 14712 733 8 24269 24271
* 0 3815
* 136 3815
s 24274
+ 24275 0
= 24276 1830
imp 24277 92
all 24278
imp 24279 92
+ 1835 24274
= 20 24281
imp 24282 92
all 24283
imp 24284 92
imp 24285 92
imp 24280 24286
imp 24287 92
imp 24288 92
imp 22348 24289
imp 24290 92
imp 24291 92
imp 823 24292
imp 24293 92
imp 24294 92
all 24295
imp 24296 92
imp 24297 92
all 24298
imp 24299 92
spec 22426 24273 22472
mp 22385 24301 5550
* 151 3815
s 24303
+ 24304 0
= 24305 3413
imp 24306 92
all 24307
imp 24308 92
+ 3418 24303
= 20 24310
imp 24311 92
all 24312
imp 24313 92
imp 24314 92
imp 24309 24315
imp 24316 92
imp 24317 92
imp 22477 24318
imp 24319 92
imp 24320 92
imp 823 24321
imp 24322 92
imp 24323 92
all 24324
imp 24325 92
imp 24326 92
all 24327
imp 24328 92
* 315 1208
+ 24330 54
= 193 24331
imp 24332 92
all 24333
imp 24334 92
imp 24335 3831
all 24336
all 24337
* 23017 8
s 24339
= 545 24340
imp 24341 92
all 24342
imp 24343 92
* 0 24340
+ 24345 136
= 20 24346
imp 24347 92
all 24348
imp 24349 92
imp 24350 92
imp 24344 24351
imp 24352 92
imp 24353 92
imp 24338 24354
imp 24355 92
imp 24356 92
imp 823 24357
imp 24358 92
imp 24359 92
all 24360
imp 24361 92
imp 24362 92
all 24363
imp 24364 92
s 24331
= 193 24366
imp 24367 92
all 24368
imp 24369 92
imp 24370 3831
all 24371
all 24372
s 23017
* 24374 8
s 24375
= 24276 24376
imp 24377 92
all 24378
imp 24379 92
* 0 24376
+ 24381 24274
= 20 24382
imp 24383 92
all 24384
imp 24385 92
imp 24386 92
imp 24380 24387
imp 24388 92
imp 24389 92
imp 24373 24390
imp 24391 92
imp 24392 92
imp 823 24393
imp 24394 92
imp 24395 92
all 24396
imp 24397 92
imp 24398 92
all 24399
imp 24400 92
imp 24365 24401
imp 1311 3831
all 24403
all 24404
= 24276 1320
imp 24406 92
all 24407
imp 24408 92
+ 1325 24274
= 20 24410
imp 24411 92
all 24412
imp 24413 92
imp 24414 92
imp 24409 24415
imp 24416 92
imp 24417 92
imp 24405 24418
imp 24419 92
imp 24420 92
imp 823 24421
imp 24422 92
imp 24423 92
all 24424
imp 24425 92
imp 24426 92
all 24427
imp 24428 92
imp 22337 24429
all 24430
spec 1348 3815 5550
spec 24431 23800 24432
spec 24402 0 24433
mp 23869 24434 5550
subst 24329 23801 1056 24249 24435
mp 24300 24302 24436
subst 4895 151 24273 24437 8560
= 11 3816
imp 24439 92
all 24440
imp 24441 92
imp 132 7568
imp 2763 24443
all 24444
spec 149 9 5550
spec 24445 0 24446
spec 16846 24273 24447
imp 24365 5544
imp 23938 24449
= 193 3765
imp 24451 92
all 24452
imp 24453 92
imp 24454 3831
all 24455
all 24456
* 23118 8
s 24458
= 545 24459
imp 24460 92
all 24461
imp 24462 92
* 0 24459
+ 24464 136
= 20 24465
imp 24466 92
all 24467
imp 24468 92
imp 24469 92
imp 24463 24470
imp 24471 92
imp 24472 92
imp 24457 24473
imp 24474 92
imp 24475 92
imp 823 24476
imp 24477 92
imp 24478 92
all 24479
imp 24480 92
imp 24481 92
all 24482
imp 24483 92
imp 24484 210
imp 23985 24485
all 24486
= 255 3740
imp 24488 92
all 24489
imp 24490 92
+ 3740 0
= 24492 1241
imp 24493 92
all 24494
imp 24495 92
spec 23487 23800 5550
mp 24036 24497 24251
= 24492 1063
imp 24499 92
all 24500
imp 24501 92
= 3973 1208
imp 24503 92
all 24504
imp 24505 92
= 3973 8
imp 24507 92
all 24508
imp 24509 92
imp 13412 24510
imp 24506 24511
= 22912 20
imp 24513 92
all 24514
imp 24515 92
= 22912 8
imp 24517 92
all 24518
imp 24519 92
imp 132 24520
imp 24516 24521
all 24522
spec 149 23800 5550
spec 24523 1056 24524
spec 24512 1208 24525
= 24492 3741
imp 24527 92
all 24528
imp 24529 92
= 3973 3993
imp 24531 92
all 24532
imp 24533 92
imp 24044 24510
imp 24534 24535
spec 24523 23801 24524
spec 24536 1056 24537
spec 126 23800 5550
mp 24530 24538 24539
mp 24036 24540 24251
mp 24502 24526 24541
mp 23711 24542 5550
mp 24496 24498 24543
+ 54 4050
= 24545 23800
spec 24489 4050 5550
+ 54 3739
= 24548 0
= 0 3740
subst 24550 23800 24065 24148 24146
= 24548 255
refl 24545
law 24553
subst 24552 4050 24064 24144 24554
subst 24549 24065 23800 24551 24555
mp 24546 24547 24556
intro 24557
mp 24491 24544 24558
spec 24487 8 24559
spec 24450 0 24560
mp 23903 24561 5550
mp 23869 24562 5550
mp 210 24448 24563
+ 3394 0
= 24565 3816
imp 24566 92
all 24567
imp 24568 92
= 11 3394
imp 24570 92
all 24571
imp 24572 92
= 28 12234
imp 24574 92
all 24575
imp 24576 92
+ 12234 0
= 24578 8
imp 24579 92
all 24580
imp 24581 92
imp 24582 132
imp 24577 24583
spec 148 55 11521
spec 24584 24273 24585
= 0 55
spec 133 55 12129
refl 55
law 24589
subst 9276 55 0 10692 24590
mp 24587 24588 24591
mp 24573 24586 24592
+ 3816 0
= 24594 3816
imp 24595 92
all 24596
imp 24597 92
* 20 3815
= 24578 24599
imp 24600 92
all 24601
imp 24602 92
+ 24599 0
= 24604 8
imp 24605 92
all 24606
imp 24607 92
imp 24608 24582
imp 24603 24609
+ 12236 0
= 24611 20
imp 24612 92
all 24613
imp 24614 92
= 24611 8
imp 24616 92
all 24617
imp 24618 92
imp 132 24619
imp 24615 24620
all 24621
spec 149 55 5550
spec 24622 24273 24623
spec 24610 24273 24624
= 24578 72
imp 24626 92
all 24627
imp 24628 92
imp 511 24629
imp 11366 24630
= 641 172
imp 24632 92
all 24633
imp 24634 92
imp 132 24635
imp 5650 24636
all 24637
spec 181 0 5550
spec 180 0 24639
spec 24638 54 24640
spec 24631 3815 24641
mp 110 24642 16924
+ 54 3710
= 24644 3815
spec 23753 3710 5550
= 24644 0
+ 54 21821
+ 54 24648
= 0 3815
= 3815 0
+ 24648 54
= 24652 0
+ 21821 54
+ 54 24654
= 24655 255
+ 21821 0
+ 54 255
= 24657 24658
spec 21982 54 21983
spec 24659 54 24660
refl 24655
law 24662
subst 24656 24654 24648 24661 24663
+ 24648 0
+ 54 24657
= 24665 24666
spec 21982 21821 21983
spec 24667 54 24668
subst 24653 24655 24649 24664 24669
s 24648
= 0 24652
+ 24648 1
s 24673
= 24674 217
add0 24648
law 24676
refl 24674
law 24678
subst 24675 24673 24648 24677 24679
addS 24648 1
law 24681
subst 24653 24674 24671 24680 24682
refl 24652
law 24684
subst 24672 24652 24671 24683 24685
= 3815 217
= 3710 0
s 21821
= 0 24654
= 24654 0
s 21847
= 24692 217
refl 24692
law 24694
subst 24693 21847 21821 21849 24695
addS 21821 1
law 24697
subst 24691 24692 24689 24696 24698
refl 24654
law 24700
subst 24690 24654 24689 24699 24701
= 3710 217
refl 3710
law 24704
subst 24703 315 21821 21839 24705
subst 24688 24689 24654 24702 24706
subst 24688 24654 24648 24661 24707
refl 3815
law 24709
subst 24687 3710 24648 24708 24710
subst 24651 24671 24652 24686 24711
subst 24651 24652 24649 24670 24712
subst 24650 3815 24649 24713 24710
= 24644 255
refl 24644
law 24716
subst 24715 3710 24648 24708 24717
subst 24647 24649 3815 24714 24718
mp 24645 24646 24719
intro 24720
mp 23755 24643 24721
mp 24569 24625 24722
= 24273 24273
= 3816 0
imp 24725 24608
spec 134 24273 5550
spec 24726 24273 24727
refl 24273
law 24729
mp 24724 24728 24730
mp 24598 24723 24731
mp 24569 24593 24732
mp 24442 24564 24733
subst 5544 24273 151 24438 24734
subst 18317 8 733 24272 24735
mp 2914 5550 24736
intro 24737
gen 24738
mp 23871 23872 24739
intro 24740
dne 24741
mp 2181 5550 24742
intro 24743
gen 24744
mp 23818 23835 24745
intro 24746
dne 24747
mp 452 5550 24748
intro 24749
gen 24750
mp 220 23799 24751
intro 24752
dne 24753
mp 2451 5550 24754
intro 24755
mp 22269 23788 24756
intro 24757
dne 24758
mp 2451 5550 24759
intro 24760
gen 24761
mp 22272 22273 24762
intro 24763
dne 24764
mp 210 5550 24765
intro 24766
= 4065 5197
imp 24768 92
all 24769
imp 24770 92
+ 5202 315
= 1063 24772
imp 24773 92
all 24774
imp 24775 92
imp 24776 92
imp 24771 24777
imp 24778 92
imp 11734 775
imp 20949 24780
imp 11911 128
imp 11644 24782
all 24783
= 10 11665
imp 24785 92
all 24786
imp 24787 92
+ 11670 8
= 1598 24789
imp 24790 92
all 24791
imp 24792 92
imp 24793 92
imp 24788 24794
imp 24795 92
imp 24796 128
imp 11678 24797
all 24798
all 24799
= 1820 1010
imp 24801 92
all 24802
imp 24803 92
imp 24804 92
imp 1008 24805
imp 24806 92
= 1820 1136
imp 24808 92
all 24809
imp 24810 92
imp 24811 92
imp 1135 24812
imp 24813 92
imp 24814 128
imp 24807 24815
all 24816
all 24817
all 24818
spec 1149 1056 5550
spec 24819 733 24820
spec 24800 20 24821
spec 24784 8 24822
spec 24781 315 24823
mp 5210 24824 5550
* 9 1063
s 24826
= 4065 24827
imp 24828 92
all 24829
imp 24830 92
* 0 24827
+ 24832 315
= 1208 24833
imp 24834 92
all 24835
imp 24836 92
imp 24837 92
imp 24831 24838
imp 24839 92
subst 668 20 315 5550 10336
subst 24840 315 20 24841 5550
mp 24779 24825 24842
subst 580 8 315 24843 11713
= 4065 8
imp 24845 92
all 24846
imp 24847 92
s 3815
s 24849
s 24850
s 24851
s 24852
s 24853
s 24854
s 24855
s 24856
s 24857
s 24858
s 24859
s 24860
+ 24861 0
= 24862 1449
imp 24863 92
all 24864
imp 24865 92
+ 1454 24860
= 20 24867
imp 24868 92
all 24869
imp 24870 92
imp 24871 92
imp 24866 24872
imp 24873 92
imp 24874 92
imp 3834 24875
imp 24876 92
imp 24877 92
imp 823 24878
imp 24879 92
imp 24880 92
all 24881
imp 24882 92
imp 24883 92
all 24884
imp 24885 92
imp 4011 2809
imp 24887 92
imp 24888 92
imp 823 24889
imp 24890 92
imp 24891 92
all 24892
imp 24893 92
imp 24894 92
all 24895
imp 24896 92
imp 4022 128
imp 24897 24898
imp 5619 1674
imp 24900 92
imp 24901 92
imp 823 24902
imp 24903 92
imp 24904 92
all 24905
imp 24906 92
imp 24907 92
all 24908
imp 24909 92
imp 5643 128
imp 24910 24911
all 24912
spec 22469 20 22470
spec 24913 0 24914
spec 24899 24860 24915
mp 3845 24916 5550
= 24862 3413
imp 24918 92
all 24919
imp 24920 92
+ 3418 24860
= 20 24922
imp 24923 92
all 24924
imp 24925 92
imp 24926 92
imp 24921 24927
imp 24928 92
imp 24929 92
imp 22477 24930
imp 24931 92
imp 24932 92
imp 823 24933
imp 24934 92
imp 24935 92
all 24936
imp 24937 92
imp 24938 92
all 24939
imp 24940 92
imp 3703 3831
all 24942
all 24943
= 545 3712
imp 24945 92
all 24946
imp 24947 92
+ 3717 136
= 20 24949
imp 24950 92
all 24951
imp 24952 92
imp 24953 92
imp 24948 24954
imp 24955 92
imp 24956 92
imp 24944 24957
imp 24958 92
imp 24959 92
imp 823 24960
imp 24961 92
imp 24962 92
all 24963
imp 24964 92
imp 24965 92
all 24966
imp 24967 92
* 3815 3815
= 24969 0
+ 54 24649
+ 54 24971
+ 54 24972
+ 54 24973
+ 54 24974
+ 54 24975
+ 54 24976
+ 54 24977
+ 54 24978
+ 54 24979
+ 54 24980
+ 54 24981
= 0 24860
= 24860 0
+ 24981 54
= 24985 0
+ 24980 54
+ 54 24987
= 24988 255
= 24987 0
+ 24979 54
+ 54 24991
= 24992 255
= 24991 0
+ 24978 54
+ 54 24995
= 24996 255
= 24995 0
+ 24977 54
+ 54 24999
= 25000 255
= 24999 0
+ 24976 54
+ 54 25003
= 25004 255
= 25003 0
+ 24975 54
+ 54 25007
= 25008 255
= 25007 0
+ 24974 54
+ 54 25011
= 25012 255
= 25011 0
+ 24973 54
+ 54 25015
= 25016 255
= 25015 0
+ 24972 54
+ 54 25019
= 25020 255
= 25019 0
+ 24971 54
+ 54 25023
= 25024 255
= 25023 0
+ 24649 54
+ 54 25027
= 25028 255
= 25027 0
+ 54 24652
= 25031 255
refl 25031
law 25033
subst 25032 24652 24649 24670 25034
+ 24649 0
+ 54 24665
= 25036 25037
spec 21982 24648 21983
spec 25038 54 25039
subst 25030 25031 24971 25035 25040
refl 25028
law 25042
subst 25029 25027 24971 25041 25043
+ 24971 0
+ 54 25036
= 25045 25046
spec 21982 24649 21983
spec 25047 54 25048
subst 25026 25028 24972 25044 25049
refl 25024
law 25051
subst 25025 25023 24972 25050 25052
+ 24972 0
+ 54 25045
= 25054 25055
spec 21982 24971 21983
spec 25056 54 25057
subst 25022 25024 24973 25053 25058
refl 25020
law 25060
subst 25021 25019 24973 25059 25061
+ 24973 0
+ 54 25054
= 25063 25064
spec 21982 24972 21983
spec 25065 54 25066
subst 25018 25020 24974 25062 25067
refl 25016
law 25069
subst 25017 25015 24974 25068 25070
+ 24974 0
+ 54 25063
= 25072 25073
spec 21982 24973 21983
spec 25074 54 25075
subst 25014 25016 24975 25071 25076
refl 25012
law 25078
subst 25013 25011 24975 25077 25079
+ 24975 0
+ 54 25072
= 25081 25082
spec 21982 24974 21983
spec 25083 54 25084
subst 25010 25012 24976 25080 25085
refl 25008
law 25087
subst 25009 25007 24976 25086 25088
+ 24976 0
+ 54 25081
= 25090 25091
spec 21982 24975 21983
spec 25092 54 25093
subst 25006 25008 24977 25089 25094
refl 25004
law 25096
subst 25005 25003 24977 25095 25097
+ 24977 0
+ 54 25090
= 25099 25100
spec 21982 24976 21983
spec 25101 54 25102
subst 25002 25004 24978 25098 25103
refl 25000
law 25105
subst 25001 24999 24978 25104 25106
+ 24978 0
+ 54 25099
= 25108 25109
spec 21982 24977 21983
spec 25110 54 25111
subst 24998 25000 24979 25107 25112
refl 24996
law 25114
subst 24997 24995 24979 25113 25115
+ 24979 0
+ 54 25108
= 25117 25118
spec 21982 24978 21983
spec 25119 54 25120
subst 24994 24996 24980 25116 25121
refl 24992
law 25123
subst 24993 24991 24980 25122 25124
+ 24980 0
+ 54 25117
= 25126 25127
spec 21982 24979 21983
spec 25128 54 25129
subst 24990 24992 24981 25125 25130
refl 24988
law 25132
subst 24989 24987 24981 25131 25133
+ 24981 0
+ 54 25126
= 25135 25136
spec 21982 24980 21983
spec 25137 54 25138
subst 24986 24988 24982 25134 25139
s 24981
= 0 24985
+ 24981 1
s 25143
= 25144 217
add0 24981
law 25146
refl 25144
law 25148
subst 25145 25143 24981 25147 25149
addS 24981 1
law 25151
subst 24986 25144 25141 25150 25152
refl 24985
law 25154
subst 25142 24985 25141 25153 25155
= 24860 217
= 24859 0
s 24980
= 0 24987
+ 24980 1
s 25161
= 25162 217
add0 24980
law 25164
refl 25162
law 25166
subst 25163 25161 24980 25165 25167
addS 24980 1
law 25169
subst 24990 25162 25159 25168 25170
refl 24987
law 25172
subst 25160 24987 25159 25171 25173
= 24859 217
= 24858 0
s 24979
= 0 24991
+ 24979 1
s 25179
= 25180 217
add0 24979
law 25182
refl 25180
law 25184
subst 25181 25179 24979 25183 25185
addS 24979 1
law 25187
subst 24994 25180 25177 25186 25188
refl 24991
law 25190
subst 25178 24991 25177 25189 25191
= 24858 217
= 24857 0
s 24978
= 0 24995
+ 24978 1
s 25197
= 25198 217
add0 24978
law 25200
refl 25198
law 25202
subst 25199 25197 24978 25201 25203
addS 24978 1
law 25205
subst 24998 25198 25195 25204 25206
refl 24995
law 25208
subst 25196 24995 25195 25207 25209
= 24857 217
= 24856 0
s 24977
= 0 24999
+ 24977 1
s 25215
= 25216 217
add0 24977
law 25218
refl 25216
law 25220
subst 25217 25215 24977 25219 25221
addS 24977 1
law 25223
subst 25002 25216 25213 25222 25224
refl 24999
law 25226
subst 25214 24999 25213 25225 25227
= 24856 217
= 24855 0
s 24976
= 0 25003
+ 24976 1
s 25233
= 25234 217
add0 24976
law 25236
refl 25234
law 25238
subst 25235 25233 24976 25237 25239
addS 24976 1
law 25241
subst 25006 25234 25231 25240 25242
refl 25003
law 25244
subst 25232 25003 25231 25243 25245
= 24855 217
= 24854 0
s 24975
= 0 25007
+ 24975 1
s 25251
= 25252 217
add0 24975
law 25254
refl 25252
law 25256
subst 25253 25251 24975 25255 25257
addS 24975 1
law 25259
subst 25010 25252 25249 25258 25260
refl 25007
law 25262
subst 25250 25007 25249 25261 25263
= 24854 217
= 24853 0
s 24974
= 0 25011
+ 24974 1
s 25269
= 25270 217
add0 24974
law 25272
refl 25270
law 25274
subst 25271 25269 24974 25273 25275
addS 24974 1
law 25277
subst 25014 25270 25267 25276 25278
refl 25011
law 25280
subst 25268 25011 25267 25279 25281
= 24853 217
= 24852 0
s 24973
= 0 25015
+ 24973 1
s 25287
= 25288 217
add0 24973
law 25290
refl 25288
law 25292
subst 25289 25287 24973 25291 25293
addS 24973 1
law 25295
subst 25018 25288 25285 25294 25296
refl 25015
law 25298
subst 25286 25015 25285 25297 25299
= 24852 217
= 24851 0
s 24972
= 0 25019
+ 24972 1
s 25305
= 25306 217
add0 24972
law 25308
refl 25306
law 25310
subst 25307 25305 24972 25309 25311
addS 24972 1
law 25313
subst 25022 25306 25303 25312 25314
refl 25019
law 25316
subst 25304 25019 25303 25315 25317
= 24851 217
= 24850 0
s 24971
= 0 25023
+ 24971 1
s 25323
= 25324 217
add0 24971
law 25326
refl 25324
law 25328
subst 25325 25323 24971 25327 25329
addS 24971 1
law 25331
subst 25026 25324 25321 25330 25332
refl 25023
law 25334
subst 25322 25023 25321 25333 25335
= 24850 217
= 24849 0
s 24649
= 0 25027
+ 24649 1
s 25341
= 25342 217
add0 24649
law 25344
refl 25342
law 25346
subst 25343 25341 24649 25345 25347
addS 24649 1
law 25349
subst 25030 25342 25339 25348 25350
refl 25027
law 25352
subst 25340 25027 25339 25351 25353
= 24849 217
refl 24849
law 25356
subst 25355 3815 24649 24713 25357
subst 25338 25339 25027 25354 25358
subst 25338 25027 24971 25041 25359
refl 24850
law 25361
subst 25337 24849 24971 25360 25362
subst 25320 25321 25023 25336 25363
subst 25320 25023 24972 25050 25364
refl 24851
law 25366
subst 25319 24850 24972 25365 25367
subst 25302 25303 25019 25318 25368
subst 25302 25019 24973 25059 25369
refl 24852
law 25371
subst 25301 24851 24973 25370 25372
subst 25284 25285 25015 25300 25373
subst 25284 25015 24974 25068 25374
refl 24853
law 25376
subst 25283 24852 24974 25375 25377
subst 25266 25267 25011 25282 25378
subst 25266 25011 24975 25077 25379
refl 24854
law 25381
subst 25265 24853 24975 25380 25382
subst 25248 25249 25007 25264 25383
subst 25248 25007 24976 25086 25384
refl 24855
law 25386
subst 25247 24854 24976 25385 25387
subst 25230 25231 25003 25246 25388
subst 25230 25003 24977 25095 25389
refl 24856
law 25391
subst 25229 24855 24977 25390 25392
subst 25212 25213 24999 25228 25393
subst 25212 24999 24978 25104 25394
refl 24857
law 25396
subst 25211 24856 24978 25395 25397
subst 25194 25195 24995 25210 25398
subst 25194 24995 24979 25113 25399
refl 24858
law 25401
subst 25193 24857 24979 25400 25402
subst 25176 25177 24991 25192 25403
subst 25176 24991 24980 25122 25404
refl 24859
law 25406
subst 25175 24858 24980 25405 25407
subst 25158 25159 24987 25174 25408
subst 25158 24987 24981 25131 25409
refl 24860
law 25411
subst 25157 24859 24981 25410 25412
subst 24984 25141 24985 25156 25413
subst 24984 24985 24982 25140 25414
subst 24983 24860 24982 25415 25412
* 24649 24649
= 25417 0
+ 24649 24978
= 25419 0
+ 24648 24978
+ 54 25421
= 25422 255
= 25421 0
+ 21821 24978
+ 54 25425
= 25426 255
spec 24659 24978 24660
refl 25426
law 25429
subst 25427 25425 24980 25428 25430
spec 24667 24978 24668
subst 25424 25426 24981 25431 25432
refl 25422
law 25434
subst 25423 25421 24981 25433 25435
spec 25038 24978 25039
subst 25420 25422 24982 25436 25437
* 54 24649
* 24648 24649
+ 25439 25440
= 25441 0
+ 24649 25440
= 25443 25036
= 25440 0
+ 24649 24974
= 25446 0
+ 24648 24974
+ 54 25448
= 25449 255
= 25448 0
+ 21821 24974
+ 54 25452
= 25453 255
spec 24659 24974 24660
refl 25453
law 25456
subst 25454 25452 24976 25455 25457
spec 24667 24974 24668
subst 25451 25453 24977 25458 25459
refl 25449
law 25461
subst 25450 25448 24977 25460 25462
spec 25038 24974 25039
subst 25447 25449 24978 25463 25464
* 21821 24649
+ 25439 25466
= 25467 0
+ 24649 25466
= 25469 25036
= 25466 0
+ 24649 24649
= 25472 0
+ 24648 24649
+ 54 25474
= 25475 255
= 25474 0
+ 21821 24649
+ 54 25478
= 25479 255
spec 24659 24649 24660
refl 25479
law 25482
subst 25480 25478 24972 25481 25483
spec 24667 24649 24668
subst 25477 25479 24973 25484 25485
refl 25475
law 25487
subst 25476 25474 24973 25486 25488
spec 25038 24649 25039
subst 25473 25475 24974 25489 25490
+ 25439 25439
= 25492 0
+ 24649 25439
= 25494 25036
= 25439 0
* 54 24648
+ 340 25497
= 25498 0
+ 54 25497
= 25500 255
= 25497 0
* 54 21821
+ 340 25503
= 25504 0
+ 54 25503
= 25506 255
= 25503 0
+ 340 340
= 25509 0
+ 54 340
= 25511 255
refl 25511
law 25513
subst 25512 340 54 21841 25514
+ 0 340
= 25509 25516
refl 25509
law 25518
subst 25517 340 54 21841 25519
subst 25510 25511 21821 25515 25520
spec 24197 54 24203
subst 25508 25509 21821 25521 25522
refl 25506
law 25524
subst 25507 25503 21821 25523 25525
+ 0 25503
= 25504 25527
refl 25504
law 25529
subst 25528 340 54 21841 25530
subst 25505 25506 24648 25526 25531
spec 24197 21821 24203
subst 25502 25504 24648 25532 25533
refl 25500
law 25535
subst 25501 25497 24648 25534 25536
+ 0 25497
= 25498 25538
refl 25498
law 25540
subst 25539 340 54 21841 25541
subst 25499 25500 24649 25537 25542
spec 24197 24648 24203
subst 25496 25498 24649 25543 25544
refl 25494
law 25546
subst 25495 25439 24649 25545 25547
+ 0 25439
= 25492 25549
refl 25492
law 25551
subst 25550 25439 24649 25545 25552
subst 25493 25494 25472 25548 25553
spec 22094 24649 22095
subst 25471 25492 25472 25554 25555
subst 25471 25472 24974 25491 25556
refl 25469
law 25558
subst 25470 25466 24974 25557 25559
+ 0 25466
= 25467 25561
refl 25467
law 25563
subst 25562 25439 24649 25545 25564
subst 25468 25469 25446 25560 25565
* 24648 0
+ 58 22076
= 25567 25568
spec 12314 21821 12315
spec 25569 24649 25570
subst 25445 25467 25446 25566 25571
subst 25445 25446 24978 25465 25572
refl 25443
law 25574
subst 25444 25440 24978 25573 25575
+ 0 25440
= 25441 25577
refl 25441
law 25579
subst 25578 25439 24649 25545 25580
subst 25442 25443 25419 25576 25581
* 24649 0
+ 58 25567
= 25583 25584
spec 12314 24648 12315
spec 25585 24649 25586
subst 25418 25441 25419 25582 25587
subst 25418 25419 24982 25438 25588
* 24649 3815
= 25590 25583
refl 25590
law 25592
subst 25591 3815 24649 24713 25593
= 24969 24273
refl 24969
law 25596
subst 25595 3815 24649 24713 25597
subst 24970 25590 25417 25594 25598
subst 24970 25417 24982 25589 25599
subst 24970 24982 24860 25416 25600
spec 3737 3815 5550
subst 24968 24969 24860 25601 25602
subst 24941 315 20 24841 25603
mp 24886 24917 25604
subst 425 0 24860 25605 10059
+ 3710 24857
= 25607 24860
= 4065 24860
imp 25609 92
spec 25610 24857 5550
= 25607 0
+ 24648 24979
= 25613 0
+ 21821 24979
+ 54 25615
= 25616 255
spec 24659 24979 24660
refl 25616
law 25619
subst 25617 25615 24981 25618 25620
spec 24667 24979 24668
subst 25614 25616 24982 25621 25622
+ 24648 24857
= 25624 24665
refl 25624
law 25626
subst 25625 24857 24979 25400 25627
+ 0 24857
= 25607 25629
refl 25607
law 25631
subst 25630 3710 24648 24708 25632
subst 25612 25624 25613 25628 25633
subst 25612 25613 24982 25623 25634
subst 25612 24982 24860 25416 25635
mp 25608 25611 25636
intro 25637
subst 24848 24860 0 25606 25638
subst 351 315 8 24844 25639
mp 210 5550 25640
intro 25641
mp 22267 24767 25642
intro 25643
dne 25644
mp 210 5550 25645
intro 25646
= 316 5197
imp 25648 92
all 25649
imp 25650 92
+ 5202 54
= 1063 25652
imp 25653 92
all 25654
imp 25655 92
imp 25656 92
imp 25651 25657
imp 25658 92
spec 24781 54 24823
mp 5210 25660 5550
= 316 24827
imp 25662 92
all 25663
imp 25664 92
+ 24832 54
= 1208 25666
imp 25667 92
all 25668
imp 25669 92
imp 25670 92
imp 25665 25671
imp 25672 92
subst 668 20 54 5550 10336
subst 25673 54 20 25674 5550
mp 25659 25661 25675
subst 580 8 54 25676 11713
+ 24849 0
= 25678 1449
imp 25679 92
all 25680
imp 25681 92
+ 1454 3815
= 20 25683
imp 25684 92
all 25685
imp 25686 92
imp 25687 92
imp 25682 25688
imp 25689 92
imp 25690 92
imp 3834 25691
imp 25692 92
imp 25693 92
imp 823 25694
imp 25695 92
imp 25696 92
all 25697
imp 25698 92
imp 25699 92
all 25700
imp 25701 92
spec 24899 3815 24915
mp 3845 25703 5550
= 25678 3413
imp 25705 92
all 25706
imp 25707 92
+ 3418 3815
= 20 25709
imp 25710 92
all 25711
imp 25712 92
imp 25713 92
imp 25708 25714
imp 25715 92
imp 25716 92
imp 22477 25717
imp 25718 92
imp 25719 92
imp 823 25720
imp 25721 92
imp 25722 92
all 25723
imp 25724 92
imp 25725 92
all 25726
imp 25727 92
spec 3698 3815 5550
subst 25728 54 20 25674 25729
mp 25702 25704 25730
subst 425 0 3815 25731 10059
+ 315 315
= 25733 3815
= 316 3815
imp 25735 92
spec 25736 315 5550
= 25733 0
+ 21821 21821
spec 24659 21821 24660
+ 21821 315
= 25741 24657
refl 25741
law 25743
subst 25742 315 21821 21839 25744
+ 0 315
= 25733 25746
refl 25733
law 25748
subst 25747 315 21821 21839 25749
subst 25738 25741 25739 25745 25750
subst 25738 25739 24649 25740 25751
subst 25738 24649 3815 24714 25752
mp 25734 25737 25753
intro 25754
subst 420 3815 0 25732 25755
subst 351 54 8 25677 25756
mp 210 5550 25757
intro 25758
mp 4082 25647 25759
intro 25760
dne 25761
intro 25762
intro 25763
gen 25764
gen 25765
intro 25766
intro 25767
intro 25768
imp 9635 5832
imp 639 25770
spec 25771 0 5550
mp 615 25772 17140
intro 25773
gen 25774
mp 22253 25769 25775
intro 25776
gen 25777
intro 25778
gen 25779
mp 22261 22265 25780
mp 22250 22258 25781
intro 25782
intro 25783
intro 25784
intro 25785
intro 25786
gen 25787
gen 25788
gen 25789
mp 4180 22242 25790
intro 25791
= 23960 733
imp 25793 92
all 25794
imp 25795 92
imp 25796 215
= 2916 22911
imp 25798 92
all 25799
imp 25800 92
= 2921 24331
* 315 1904
+ 25803 54
= 193 25804
imp 25805 92
all 25806
imp 25807 92
imp 25808 1618
all 25809
all 25810
s 3756
* 25812 8
s 25813
= 1622 25814
imp 25815 92
all 25816
imp 25817 92
* 0 25814
+ 25819 733
= 20 25820
imp 25821 92
all 25822
imp 25823 92
imp 25824 92
imp 25818 25825
imp 25826 92
imp 25827 92
imp 25811 25828
imp 25829 92
imp 25830 92
imp 823 25831
imp 25832 92
imp 25833 92
all 25834
imp 25835 92
imp 25836 92
all 25837
imp 25838 92
imp 25839 2973
imp 25840 92
imp 25841 92
imp 25802 25842
imp 25843 92
imp 25844 92
all 25845
imp 25846 92
imp 25847 92
all 25848
imp 25849 92
imp 25850 92
all 25851
imp 25852 92
imp 25853 92
all 25854
imp 25855 92
imp 25801 25856
imp 25857 92
imp 25797 25858
imp 25859 92
imp 25860 92
all 25861
+ 23017 0
= 25863 20
imp 25864 92
all 25865
imp 25866 92
imp 25867 215
= 28 3753
imp 25869 92
all 25870
imp 25871 92
= 1818 3765
* 315 1933
+ 25874 54
= 193 25875
imp 25876 92
all 25877
imp 25878 92
imp 25879 1618
all 25880
all 25881
* 315 1941
+ 25883 54
s 25884
* 25885 8
s 25886
= 1622 25887
imp 25888 92
all 25889
imp 25890 92
* 0 25887
+ 25892 733
= 20 25893
imp 25894 92
all 25895
imp 25896 92
imp 25897 92
imp 25891 25898
imp 25899 92
imp 25900 92
imp 25882 25901
imp 25902 92
imp 25903 92
imp 823 25904
imp 25905 92
imp 25906 92
all 25907
imp 25908 92
imp 25909 92
all 25910
imp 25911 92
imp 25912 2455
imp 25913 92
imp 25914 92
imp 25873 25915
imp 25916 92
imp 25917 92
all 25918
imp 25919 92
imp 25920 92
all 25921
imp 25922 92
imp 25923 92
all 25924
imp 25925 92
imp 25926 92
all 25927
imp 25928 92
imp 25872 25929
imp 25930 92
imp 25868 25931
imp 25932 92
imp 25933 92
all 25934
imp 25935 92
spec 2757 3740 5550
spec 25936 136 25937
= 769 170
imp 25939 92
all 25940
imp 25941 92
= 137 768
imp 25943 92
all 25944
imp 25945 92
= 152 6362
imp 25947 92
all 25948
imp 25949 92
= 18318 8
imp 25951 92
all 25952
imp 25953 92
imp 25954 1154
imp 25950 25955
spec 9752 670 9753
spec 25956 172 25957
s 23588
+ 25959 0
= 25960 734
imp 25961 92
all 25962
imp 25963 92
imp 25964 215
= 1622 23588
imp 25966 92
all 25967
imp 25968 92
+ 1623 136
+ 1623 1208
= 25970 25971
+ 1905 1904
= 193 25973
imp 25974 92
all 25975
imp 25976 92
imp 25977 1618
all 25978
all 25979
+ 2196 1820
s 25981
* 25982 8
s 25983
= 1622 25984
imp 25985 92
all 25986
imp 25987 92
* 0 25984
+ 25989 733
= 20 25990
imp 25991 92
all 25992
imp 25993 92
imp 25994 92
imp 25988 25995
imp 25996 92
imp 25997 92
imp 25980 25998
imp 25999 92
imp 26000 92
imp 823 26001
imp 26002 92
imp 26003 92
all 26004
imp 26005 92
imp 26006 92
all 26007
imp 26008 92
= 448 2380
imp 26010 92
all 26011
imp 26012 92
+ 2385 151
= 20 26014
imp 26015 92
all 26016
imp 26017 92
imp 26018 92
imp 26013 26019
imp 26020 92
imp 26021 92
imp 2377 26022
imp 26023 92
imp 26024 92
imp 823 26025
imp 26026 92
imp 26027 92
all 26028
imp 26029 92
imp 26030 92
all 26031
imp 26032 92
imp 26033 2338
imp 26034 92
imp 26035 92
imp 26009 26036
imp 26037 92
imp 26038 92
imp 25972 26039
imp 26040 92
imp 26041 92
all 26042
imp 26043 92
imp 26044 92
all 26045
imp 26046 92
imp 26047 92
all 26048
imp 26049 92
imp 26050 92
all 26051
imp 26052 92
imp 25969 26053
imp 26054 92
imp 25965 26055
imp 26056 92
* 25959 1063
s 26058
= 545 26059
imp 26060 92
all 26061
imp 26062 92
* 0 26059
+ 26064 136
= 1208 26065
imp 26066 92
all 26067
imp 26068 92
imp 26069 92
imp 26063 26070
imp 26071 92
= 448 10873
imp 26073 92
all 26074
imp 26075 92
+ 10878 151
= 1208 26077
imp 26078 92
all 26079
imp 26080 92
imp 26081 92
imp 26076 26082
imp 26083 92
= 23593 1056
imp 26085 92
all 26086
imp 26087 92
+ 1307 1056
+ 26089 0
= 26090 1063
imp 26091 92
all 26092
imp 26093 92
= 1622 10905
imp 26095 92
all 26096
imp 26097 92
+ 10910 733
= 1241 26099
imp 26100 92
all 26101
imp 26102 92
imp 26103 92
imp 26098 26104
imp 26105 92
s 26089
* 26107 1208
s 26108
= 448 26109
imp 26110 92
all 26111
imp 26112 92
* 0 26109
+ 26114 151
= 1241 26115
imp 26116 92
all 26117
imp 26118 92
imp 26119 92
imp 26113 26120
imp 26121 92
+ 26107 0
= 26123 1307
imp 26124 92
all 26125
imp 26126 92
imp 26127 215
= 2910 26089
imp 26129 92
all 26130
imp 26131 92
+ 1828 136
= 26133 22581
+ 6278 1933
= 193 26135
imp 26136 92
all 26137
imp 26138 92
imp 26139 1618
all 26140
all 26141
+ 1942 1941
s 26143
* 26144 8
s 26145
= 1622 26146
imp 26147 92
all 26148
imp 26149 92
* 0 26146
+ 26151 733
= 20 26152
imp 26153 92
all 26154
imp 26155 92
imp 26156 92
imp 26150 26157
imp 26158 92
imp 26159 92
imp 26142 26160
imp 26161 92
imp 26162 92
imp 823 26163
imp 26164 92
imp 26165 92
all 26166
imp 26167 92
imp 26168 92
all 26169
imp 26170 92
imp 21048 1618
all 26172
all 26173
* 21398 8
s 26175
= 448 26176
imp 26177 92
all 26178
imp 26179 92
* 0 26176
+ 26181 151
= 20 26182
imp 26183 92
all 26184
imp 26185 92
imp 26186 92
imp 26180 26187
imp 26188 92
imp 26189 92
imp 26174 26190
imp 26191 92
imp 26192 92
imp 823 26193
imp 26194 92
imp 26195 92
all 26196
imp 26197 92
imp 26198 92
all 26199
imp 26200 92
imp 26201 2338
imp 26202 92
imp 26203 92
imp 26171 26204
imp 26205 92
imp 26206 92
imp 26134 26207
imp 26208 92
imp 26209 92
all 26210
imp 26211 92
imp 26212 92
all 26213
imp 26214 92
imp 26215 92
all 26216
imp 26217 92
imp 26218 92
all 26219
imp 26220 92
imp 26132 26221
imp 26222 92
imp 26128 26223
imp 26224 92
= 152 4534
imp 26226 92
all 26227
imp 26228 92
imp 26225 26229
imp 26122 26230
imp 26106 26231
imp 10450 26232
imp 26094 26233
+ 22589 0
= 26235 1208
imp 26236 92
all 26237
imp 26238 92
= 6375 1658
imp 26240 92
all 26241
imp 26242 92
= 2910 10962
imp 26244 92
all 26245
imp 26246 92
+ 10967 1056
= 1598 26248
imp 26249 92
all 26250
imp 26251 92
imp 26252 92
imp 26247 26253
imp 26254 92
* 22590 1241
s 26256
= 193 26257
imp 26258 92
all 26259
imp 26260 92
* 0 26257
+ 26262 20
= 1598 26263
imp 26264 92
all 26265
imp 26266 92
imp 26267 92
imp 26261 26268
imp 26269 92
+ 22590 0
= 26271 1658
imp 26272 92
all 26273
imp 26274 92
imp 26275 215
= 1882 22589
imp 26277 92
all 26278
imp 26279 92
+ 2231 136
+ 2231 1598
= 26281 26282
+ 6477 1896
= 193 26284
imp 26285 92
all 26286
imp 26287 92
imp 26288 1618
all 26289
all 26290
s 25973
* 26292 8
s 26293
= 1622 26294
imp 26295 92
all 26296
imp 26297 92
* 0 26294
+ 26299 733
= 20 26300
imp 26301 92
all 26302
imp 26303 92
imp 26304 92
imp 26298 26305
imp 26306 92
imp 26307 92
imp 26291 26308
imp 26309 92
imp 26310 92
imp 823 26311
imp 26312 92
imp 26313 92
all 26314
imp 26315 92
imp 26316 92
all 26317
imp 26318 92
= 193 6477
imp 26320 92
all 26321
imp 26322 92
imp 26323 1618
all 26324
all 26325
s 1905
* 26327 8
s 26328
= 448 26329
imp 26330 92
all 26331
imp 26332 92
* 0 26329
+ 26334 151
= 20 26335
imp 26336 92
all 26337
imp 26338 92
imp 26339 92
imp 26333 26340
imp 26341 92
imp 26342 92
imp 26326 26343
imp 26344 92
imp 26345 92
imp 823 26346
imp 26347 92
imp 26348 92
all 26349
imp 26350 92
imp 26351 92
all 26352
imp 26353 92
imp 26354 2338
imp 26355 92
imp 26356 92
imp 26319 26357
imp 26358 92
imp 26359 92
imp 26283 26360
imp 26361 92
imp 26362 92
all 26363
imp 26364 92
imp 26365 92
all 26366
imp 26367 92
imp 26368 92
all 26369
imp 26370 92
imp 26371 92
all 26372
imp 26373 92
imp 26280 26374
imp 26375 92
imp 26276 26376
imp 26377 92
= 28 17573
imp 26379 92
all 26380
imp 26381 92
imp 26378 26382
imp 26270 26383
imp 26255 26384
imp 26243 26385
imp 26239 26386
all 26387
+ 25971 0
= 26389 1241
imp 26390 92
all 26391
imp 26392 92
= 6228 1623
imp 26394 92
all 26395
imp 26396 92
* 20733 1598
s 26398
= 545 26399
imp 26400 92
all 26401
imp 26402 92
* 0 26399
+ 26404 136
= 1820 26405
imp 26406 92
all 26407
imp 26408 92
imp 26409 92
imp 26403 26410
imp 26411 92
s 25971
* 26413 1598
s 26414
= 193 26415
imp 26416 92
all 26417
imp 26418 92
* 0 26415
+ 26420 20
= 1820 26421
imp 26422 92
all 26423
imp 26424 92
imp 26425 92
imp 26419 26426
imp 26427 92
+ 26413 0
= 26429 1623
imp 26430 92
all 26431
imp 26432 92
imp 26433 215
= 7717 25971
imp 26435 92
all 26436
imp 26437 92
+ 2196 136
= 26439 25981
+ 6642 6234
= 193 26441
imp 26442 92
all 26443
imp 26444 92
imp 26445 1618
all 26446
all 26447
s 26135
* 26449 8
s 26450
= 1622 26451
imp 26452 92
all 26453
imp 26454 92
* 0 26451
+ 26456 733
= 20 26457
imp 26458 92
all 26459
imp 26460 92
imp 26461 92
imp 26455 26462
imp 26463 92
imp 26464 92
imp 26448 26465
imp 26466 92
imp 26467 92
imp 823 26468
imp 26469 92
imp 26470 92
all 26471
imp 26472 92
imp 26473 92
all 26474
imp 26475 92
= 193 6642
imp 26477 92
all 26478
imp 26479 92
imp 26480 1618
all 26481
all 26482
s 6278
* 26484 8
s 26485
= 448 26486
imp 26487 92
all 26488
imp 26489 92
* 0 26486
+ 26491 151
= 20 26492
imp 26493 92
all 26494
imp 26495 92
imp 26496 92
imp 26490 26497
imp 26498 92
imp 26499 92
imp 26483 26500
imp 26501 92
imp 26502 92
imp 823 26503
imp 26504 92
imp 26505 92
all 26506
imp 26507 92
imp 26508 92
all 26509
imp 26510 92
imp 26511 2338
imp 26512 92
imp 26513 92
imp 26476 26514
imp 26515 92
imp 26516 92
imp 26440 26517
imp 26518 92
imp 26519 92
all 26520
imp 26521 92
imp 26522 92
all 26523
imp 26524 92
imp 26525 92
all 26526
imp 26527 92
imp 26528 92
all 26529
imp 26530 92
imp 26438 26531
imp 26532 92
imp 26434 26533
imp 26534 92
imp 26535 3960
imp 26428 26536
imp 26412 26537
imp 26397 26538
imp 26393 26539
all 26540
all 26541
+ 22702 0
= 26543 1598
imp 26544 92
all 26545
imp 26546 92
= 152 1828
imp 26548 92
all 26549
imp 26550 92
* 2637 1820
s 26552
= 545 26553
imp 26554 92
all 26555
imp 26556 92
* 0 26553
+ 26558 136
= 1941 26559
imp 26560 92
all 26561
imp 26562 92
imp 26563 92
imp 26557 26564
imp 26565 92
* 22703 1820
s 26567
= 193 26568
imp 26569 92
all 26570
imp 26571 92
* 0 26568
+ 26573 20
= 1941 26574
imp 26575 92
all 26576
imp 26577 92
imp 26578 92
imp 26572 26579
imp 26580 92
+ 22703 0
= 26582 1828
imp 26583 92
all 26584
imp 26585 92
imp 26586 215
= 7840 22702
imp 26588 92
all 26589
imp 26590 92
+ 1942 136
+ 1942 1063
= 26592 26593
+ 6803 1941
= 193 26595
imp 26596 92
all 26597
imp 26598 92
imp 26599 1618
all 26600
all 26601
+ 6477 1598
s 26603
* 26604 8
s 26605
= 1622 26606
imp 26607 92
all 26608
imp 26609 92
* 0 26606
+ 26611 733
= 20 26612
imp 26613 92
all 26614
imp 26615 92
imp 26616 92
imp 26610 26617
imp 26618 92
imp 26619 92
imp 26602 26620
imp 26621 92
imp 26622 92
imp 823 26623
imp 26624 92
imp 26625 92
all 26626
imp 26627 92
imp 26628 92
all 26629
imp 26630 92
= 193 6803
imp 26632 92
all 26633
imp 26634 92
imp 26635 1618
all 26636
all 26637
s 6477
* 26639 8
s 26640
= 448 26641
imp 26642 92
all 26643
imp 26644 92
* 0 26641
+ 26646 151
= 20 26647
imp 26648 92
all 26649
imp 26650 92
imp 26651 92
imp 26645 26652
imp 26653 92
imp 26654 92
imp 26638 26655
imp 26656 92
imp 26657 92
imp 823 26658
imp 26659 92
imp 26660 92
all 26661
imp 26662 92
imp 26663 92
all 26664
imp 26665 92
imp 26666 2338
imp 26667 92
imp 26668 92
imp 26631 26669
imp 26670 92
imp 26671 92
imp 26594 26672
imp 26673 92
imp 26674 92
all 26675
imp 26676 92
imp 26677 92
all 26678
imp 26679 92
imp 26680 92
all 26681
imp 26682 92
imp 26683 92
all 26684
imp 26685 92
imp 26591 26686
imp 26687 92
imp 26587 26688
imp 26689 92
imp 26690 3960
imp 26581 26691
imp 26566 26692
imp 26551 26693
imp 26547 26694
all 26695
all 26696
all 26697
= 3851 1820
imp 26699 92
all 26700
imp 26701 92
* 734 1941
s 26703
= 545 26704
imp 26705 92
all 26706
imp 26707 92
* 0 26704
+ 26709 136
= 1904 26710
imp 26711 92
all 26712
imp 26713 92
imp 26714 92
imp 26708 26715
imp 26716 92
* 3871 1941
s 26718
= 193 26719
imp 26720 92
all 26721
imp 26722 92
* 0 26719
+ 26724 20
= 1904 26725
imp 26726 92
all 26727
imp 26728 92
imp 26729 92
imp 26723 26730
imp 26731 92
imp 26732 3961
imp 26717 26733
imp 2186 26734
imp 26702 26735
all 26736
all 26737
all 26738
all 26739
spec 26740 447 5550
spec 26698 151 26741
spec 26542 136 26742
spec 26388 20 26743
spec 26234 0 26744
= 22911 0
+ 54 22515
= 0 23588
= 23588 0
+ 11128 151
+ 11130 0
= 26751 10711
spec 21982 151 21983
spec 26752 151 26753
= 23588 11152
refl 22505
law 26756
subst 26755 447 11128 11175 26757
subst 26749 26750 26747 26754 26758
subst 26748 22505 26747 26759 26757
+ 733 733
+ 26761 54
= 26762 0
+ 151 11128
spec 10712 151 10718
+ 733 11156
= 26766 2916
refl 22521
law 26768
subst 26767 3546 11128 11155 26769
+ 26761 0
+ 733 2916
= 26771 26772
spec 10737 151 10738
spec 26773 54 26774
subst 26763 22521 26764 26770 26775
subst 26763 26764 26747 26765 26776
= 22911 21867
= 5722 0
* 21821 733
= 26780 0
+ 5707 5707
= 26782 0
+ 733 5707
= 26784 2916
spec 59 151 5550
refl 22545
law 26787
subst 26785 5465 151 26786 26788
+ 0 5707
= 26782 26790
refl 22542
law 26792
subst 26791 5465 151 26786 26793
subst 26783 22545 22515 26789 26794
spec 22094 151 22095
subst 26781 22542 22515 26795 26796
= 5722 10622
refl 3971
law 26799
subst 26798 315 21821 21839 26800
subst 26779 22539 22515 26797 26801
refl 3972
law 26803
subst 26778 3971 22515 26802 26804
subst 26746 22516 26747 26777 26805
subst 26746 26747 22505 26760 26806
subst 5058 3972 22505 26807 5550
mp 26088 26745 26808
mp 10446 26809 10475
mp 26084 26810 5550
* 9 1208
s 26812
= 448 26813
imp 26814 92
all 26815
imp 26816 92
* 0 26813
+ 26818 151
= 1241 26819
imp 26820 92
all 26821
imp 26822 92
imp 26823 92
imp 26817 26824
imp 26825 92
subst 26826 3972 22505 26807 5550
mp 26072 26811 26827
= 10 1307
imp 26829 92
all 26830
imp 26831 92
imp 26832 502
= 26133 151
imp 26201 2264
imp 26835 92
imp 26836 92
imp 2043 26837
imp 26838 92
imp 26839 92
imp 26834 26840
imp 26841 92
imp 26842 92
all 26843
imp 26844 92
imp 26845 92
all 26846
imp 26847 92
imp 26848 92
all 26849
imp 26850 92
imp 26851 92
all 26852
imp 26853 92
imp 10454 26854
imp 26855 92
imp 26833 26856
imp 26857 92
+ 151 447
= 26859 3972
+ 733 734
= 26861 22911
= 25863 1056
imp 26863 92
all 26864
imp 26865 92
imp 26866 215
= 1889 3753
imp 26868 92
all 26869
imp 26870 92
= 1894 3765
imp 25912 2867
imp 26873 92
imp 26874 92
imp 26872 26875
imp 26876 92
imp 26877 92
all 26878
imp 26879 92
imp 26880 92
all 26881
imp 26882 92
imp 26883 92
all 26884
imp 26885 92
imp 26886 92
all 26887
imp 26888 92
imp 26871 26889
imp 26890 92
imp 26867 26891
imp 26892 92
= 25863 1307
imp 26894 92
all 26895
imp 26896 92
imp 26897 215
= 2910 3753
imp 26899 92
all 26900
imp 26901 92
= 26133 3765
imp 25912 26204
imp 26904 92
imp 26905 92
imp 26903 26906
imp 26907 92
imp 26908 92
all 26909
imp 26910 92
imp 26911 92
all 26912
imp 26913 92
imp 26914 92
all 26915
imp 26916 92
imp 26917 92
all 26918
imp 26919 92
imp 26902 26920
imp 26921 92
imp 26898 26922
imp 26923 92
imp 26893 26924
imp 26862 26925
= 10734 3753
+ 23118 0
= 26928 1063
imp 26929 92
all 26930
imp 26931 92
imp 26932 215
= 6375 23097
imp 26934 92
all 26935
imp 26936 92
* 315 1598
+ 26938 54
= 5412 26939
* 315 1896
+ 26941 54
= 193 26942
imp 26943 92
all 26944
imp 26945 92
imp 26946 1618
all 26947
all 26948
s 25804
* 26950 8
s 26951
= 1622 26952
imp 26953 92
all 26954
imp 26955 92
* 0 26952
+ 26957 733
= 20 26958
imp 26959 92
all 26960
imp 26961 92
imp 26962 92
imp 26956 26963
imp 26964 92
imp 26965 92
imp 26949 26966
imp 26967 92
imp 26968 92
imp 823 26969
imp 26970 92
imp 26971 92
all 26972
imp 26973 92
imp 26974 92
all 26975
imp 26976 92
imp 26977 13107
imp 26978 92
imp 26979 92
imp 26940 26980
imp 26981 92
imp 26982 92
all 26983
imp 26984 92
imp 26985 92
all 26986
imp 26987 92
imp 26988 92
all 26989
imp 26990 92
imp 26991 92
all 26992
imp 26993 92
imp 26937 26994
imp 26995 92
imp 26933 26996
imp 26997 92
= 26928 20
imp 26999 92
all 27000
imp 27001 92
imp 27002 215
= 28 23097
imp 27004 92
all 27005
imp 27006 92
= 1818 26939
imp 26977 2455
imp 27009 92
imp 27010 92
imp 27008 27011
imp 27012 92
imp 27013 92
all 27014
imp 27015 92
imp 27016 92
all 27017
imp 27018 92
imp 27019 92
all 27020
imp 27021 92
imp 27022 92
all 27023
imp 27024 92
imp 27007 27025
imp 27026 92
imp 27003 27027
imp 27028 92
imp 26998 27029
imp 26927 27030
all 27031
= 21 23097
+ 24366 0
= 27034 136
imp 27035 92
all 27036
imp 27037 92
imp 27038 215
= 137 24331
imp 27040 92
all 27041
imp 27042 92
= 2487 3756
* 315 6234
+ 27045 54
= 193 27046
imp 27047 92
all 27048
imp 27049 92
imp 27050 1618
all 27051
all 27052
s 25875
* 27054 8
s 27055
= 1622 27056
imp 27057 92
all 27058
imp 27059 92
* 0 27056
+ 27061 733
= 20 27062
imp 27063 92
all 27064
imp 27065 92
imp 27066 92
imp 27060 27067
imp 27068 92
imp 27069 92
imp 27053 27070
imp 27071 92
imp 27072 92
imp 823 27073
imp 27074 92
imp 27075 92
all 27076
imp 27077 92
imp 27078 92
all 27079
imp 27080 92
imp 27081 2564
imp 27082 92
imp 27083 92
imp 27044 27084
imp 27085 92
imp 27086 92
all 27087
imp 27088 92
imp 27089 92
all 27090
imp 27091 92
imp 27092 92
all 27093
imp 27094 92
imp 27095 92
all 27096
imp 27097 92
imp 27043 27098
imp 27099 92
imp 27039 27100
imp 27101 92
= 27034 20
imp 27103 92
all 27104
imp 27105 92
imp 27106 215
= 28 24331
imp 27108 92
all 27109
imp 27110 92
= 1818 3756
imp 27081 2455
imp 27113 92
imp 27114 92
imp 27112 27115
imp 27116 92
imp 27117 92
all 27118
imp 27119 92
imp 27120 92
all 27121
imp 27122 92
imp 27123 92
all 27124
imp 27125 92
imp 27126 92
all 27127
imp 27128 92
imp 27111 27129
imp 27130 92
imp 27107 27131
imp 27132 92
imp 27102 27133
imp 27033 27134
all 27135
all 27136
spec 2795 3972 5550
spec 27137 151 27138
spec 27032 447 27139
spec 26926 0 27140
= 26861 0
= 0 22911
subst 27143 3972 26747 26806 26804
= 26861 2916
refl 26859
law 27146
subst 27145 447 11128 11175 27147
subst 27142 26764 26747 26765 27148
subst 27142 26747 3972 27144 27149
mp 26860 27141 27150
mp 25860 27151 5550
subst 26858 3972 22505 26807 27152
mp 26057 26828 27153
mp 25946 25958 27154
= 18318 4534
imp 27156 92
all 27157
imp 27158 92
imp 132 27159
imp 19909 27160
all 19915
= 6375 136
imp 27163 92
all 27164
imp 27165 92
= 19916 172
imp 27167 92
all 27168
imp 27169 92
imp 132 27170
imp 27166 27171
all 27172
all 27173
spec 181 136 5550
spec 27174 136 27175
spec 27162 0 27176
spec 27161 8 27177
spec 110 136 5550
mp 9325 27178 27179
imp 26866 502
imp 1969 2264
imp 27182 92
imp 27183 92
imp 25912 27184
imp 27185 92
imp 27186 92
imp 26872 27187
imp 27188 92
imp 27189 92
all 27190
imp 27191 92
imp 27192 92
all 27193
imp 27194 92
imp 27195 92
all 27196
imp 27197 92
imp 27198 92
all 27199
imp 27200 92
imp 26871 27201
imp 27202 92
imp 27181 27203
imp 27204 92
imp 23046 132
imp 27205 27206
imp 26932 502
imp 26977 14167
imp 27209 92
imp 27210 92
imp 26940 27211
imp 27212 92
imp 27213 92
all 27214
imp 27215 92
imp 27216 92
all 27217
imp 27218 92
imp 27219 92
all 27220
imp 27221 92
imp 27222 92
all 27223
imp 27224 92
imp 26937 27225
imp 27226 92
imp 27208 27227
imp 27228 92
imp 23144 132
imp 27229 27230
all 27231
spec 3849 151 5550
spec 27232 0 27233
spec 27207 8 27234
imp 18317 502
= 1894 151
imp 2043 27184
imp 27238 92
imp 27239 92
imp 27237 27240
imp 27241 92
imp 27242 92
all 27243
imp 27244 92
imp 27245 92
all 27246
imp 27247 92
imp 27248 92
all 27249
imp 27250 92
imp 27251 92
all 27252
imp 27253 92
imp 10458 27254
imp 27255 92
imp 27236 27256
imp 27257 92
subst 27258 3972 3972 26804 5550
mp 25860 27235 27259
mp 24910 27260 5550
mp 228 27180 27261
mp 25942 27155 27262
mp 6208 5550 27263
intro 27264
gen 27265
mp 25862 25938 27266
intro 27267
dne 27268
intro 27269
intro 27270
intro 27271
intro 27272
intro 27273
gen 27274
gen 27275
gen 27276
gen 27277
gen 27278
gen 27279
gen 27280
mp 4034 25792 27281
intro 27282
= 193 9130
imp 27284 92
all 27285
imp 27286 92
imp 27287 3525
all 27288
all 27289
* 5723 8
s 27291
= 545 27292
imp 27293 92
all 27294
imp 27295 92
* 0 27292
+ 27297 136
= 20 27298
imp 27299 92
all 27300
imp 27301 92
imp 27302 92
imp 27296 27303
imp 27304 92
imp 27305 92
imp 27290 27306
imp 27307 92
imp 27308 92
imp 823 27309
imp 27310 92
imp 27311 92
all 27312
imp 27313 92
imp 27314 92
all 27315
imp 27316 92
= 23914 151
imp 27318 92
all 27319
imp 27320 92
imp 27321 630
= 152 3972
imp 27323 92
all 27324
imp 27325 92
= 2187 23097
= 193 25884
imp 27328 92
all 27329
imp 27330 92
imp 27331 1618
all 27332
all 27333
s 26939
* 27335 8
s 27336
= 1622 27337
imp 27338 92
all 27339
imp 27340 92
* 0 27337
+ 27342 733
= 20 27343
imp 27344 92
all 27345
imp 27346 92
imp 27347 92
imp 27341 27348
imp 27349 92
imp 27350 92
imp 27334 27351
imp 27352 92
imp 27353 92
imp 823 27354
imp 27355 92
imp 27356 92
all 27357
imp 27358 92
imp 27359 92
all 27360
imp 27361 92
imp 27362 3110
imp 27363 92
imp 27364 92
imp 27327 27365
imp 27366 92
imp 27367 92
all 27368
imp 27369 92
imp 27370 92
all 27371
imp 27372 92
imp 27373 92
all 27374
imp 27375 92
imp 27376 92
all 27377
imp 27378 92
imp 27326 27379
imp 27380 92
imp 27322 27381
imp 27382 92
= 193 24330
imp 27384 92
all 27385
imp 27386 92
imp 27387 3525
all 27388
all 27389
* 9108 8
s 27391
= 545 27392
imp 27393 92
all 27394
imp 27395 92
* 0 27392
+ 27397 136
= 20 27398
imp 27399 92
all 27400
imp 27401 92
imp 27402 92
imp 27396 27403
imp 27404 92
imp 27405 92
imp 27390 27406
imp 27407 92
imp 27408 92
imp 823 27409
imp 27410 92
imp 27411 92
all 27412
imp 27413 92
imp 27414 92
all 27415
imp 27416 92
imp 27417 145
imp 27383 27418
imp 25796 502
imp 2970 2264
imp 27421 92
imp 27422 92
imp 25839 27423
imp 27424 92
imp 27425 92
imp 25802 27426
imp 27427 92
imp 27428 92
all 27429
imp 27430 92
imp 27431 92
all 27432
imp 27433 92
imp 27434 92
all 27435
imp 27436 92
imp 27437 92
all 27438
imp 27439 92
imp 25801 27440
imp 27441 92
imp 27420 27442
imp 27443 92
= 193 3764
imp 27445 92
all 27446
imp 27447 92
imp 27448 3525
all 27449
all 27450
* 9131 8
s 27452
= 545 27453
imp 27454 92
all 27455
imp 27456 92
* 0 27453
+ 27458 136
= 20 27459
imp 27460 92
all 27461
imp 27462 92
imp 27463 92
imp 27457 27464
imp 27465 92
imp 27466 92
imp 27451 27467
imp 27468 92
imp 27469 92
imp 823 27470
imp 27471 92
imp 27472 92
all 27473
imp 27474 92
imp 27475 92
all 27476
imp 27477 92
imp 27478 132
imp 27444 27479
all 27480
= 25863 136
imp 27482 92
all 27483
imp 27484 92
imp 27485 502
= 137 3753
imp 27487 92
all 27488
imp 27489 92
= 2487 3765
imp 25912 2539
imp 27492 92
imp 27493 92
imp 27491 27494
imp 27495 92
imp 27496 92
all 27497
imp 27498 92
imp 27499 92
all 27500
imp 27501 92
imp 27502 92
all 27503
imp 27504 92
imp 27505 92
all 27506
imp 27507 92
imp 27490 27508
imp 27509 92
imp 27486 27510
imp 27511 92
= 193 26938
imp 27513 92
all 27514
imp 27515 92
imp 27516 3525
all 27517
all 27518
s 24330
* 27520 8
s 27521
= 545 27522
imp 27523 92
all 27524
imp 27525 92
* 0 27522
+ 27527 136
= 20 27528
imp 27529 92
all 27530
imp 27531 92
imp 27532 92
imp 27526 27533
imp 27534 92
imp 27535 92
imp 27519 27536
imp 27537 92
imp 27538 92
imp 823 27539
imp 27540 92
imp 27541 92
all 27542
imp 27543 92
imp 27544 92
all 27545
imp 27546 92
imp 27547 132
imp 27512 27548
all 27549
all 27550
spec 3619 4050 5550
spec 27551 20 27552
spec 27481 8 27553
spec 27419 0 27554
mp 3814 27555 5550
imp 4022 27417
= 193 3752
imp 27558 92
all 27559
imp 27560 92
imp 27561 3525
all 27562
all 27563
* 5556 8
s 27565
= 545 27566
imp 27567 92
all 27568
imp 27569 92
* 0 27566
+ 27571 136
= 20 27572
imp 27573 92
all 27574
imp 27575 92
imp 27576 92
imp 27570 27577
imp 27578 92
imp 27579 92
imp 27564 27580
imp 27581 92
imp 27582 92
imp 823 27583
imp 27584 92
imp 27585 92
all 27586
imp 27587 92
imp 27588 92
all 27589
imp 27590 92
imp 22337 27591
all 27592
imp 3703 3525
all 27594
all 27595
= 25678 3712
imp 27597 92
all 27598
imp 27599 92
+ 3717 3815
= 20 27601
imp 27602 92
all 27603
imp 27604 92
imp 27605 92
imp 27600 27606
imp 27607 92
imp 27608 92
imp 27596 27609
imp 27610 92
imp 27611 92
imp 823 27612
imp 27613 92
imp 27614 92
all 27615
imp 27616 92
imp 27617 92
all 27618
imp 27619 92
imp 27596 24957
imp 27621 92
imp 27622 92
imp 823 27623
imp 27624 92
imp 27625 92
all 27626
imp 27627 92
imp 27628 92
all 27629
imp 27630 92
imp 1306 27591
all 27632
all 27633
imp 27631 27634
imp 1201 3525
all 27636
all 27637
imp 27638 1295
imp 27639 92
imp 27640 92
imp 823 27641
imp 27642 92
imp 27643 92
all 27644
imp 27645 92
imp 27646 92
all 27647
imp 27648 92
imp 3625 3525
all 27650
all 27651
imp 27652 3646
imp 27653 92
imp 27654 92
imp 823 27655
imp 27656 92
imp 27657 92
all 27658
imp 27659 92
imp 27660 92
all 27661
imp 27662 92
imp 1306 27663
all 27664
all 27665
imp 27649 27666
all 27667
spec 3663 315 5550
spec 27668 315 27669
spec 27635 3815 27670
* 315 315
= 27672 0
* 21821 21821
= 27674 0
+ 25503 25503
= 27676 0
+ 21821 25503
= 27678 24657
refl 27678
law 27680
subst 27679 25503 21821 25523 27681
= 27676 25527
refl 27676
law 27684
subst 27683 25503 21821 25523 27685
subst 27677 27678 25739 27682 27686
spec 22094 21821 22095
subst 27675 27676 25739 27687 27688
subst 27675 25739 24649 25740 27689
* 21821 315
= 27691 22076
refl 27691
law 27693
subst 27692 315 21821 21839 27694
* 0 315
= 27672 27696
refl 27672
law 27698
subst 27697 315 21821 21839 27699
subst 27673 27691 27674 27695 27700
subst 27673 27674 24649 27690 27701
subst 27673 24649 3815 24714 27702
spec 3737 315 5550
subst 27631 27672 3815 27703 27704
mp 27620 27671 27705
spec 27593 20 27706
spec 27557 0 27707
mp 3845 27708 5550
mp 27317 27556 27709
intro 27710
intro 27711
gen 27712
gen 27713
gen 27714
mp 3850 27283 27715
intro 27716
imp 3668 1370
all 27718
all 27719
imp 27720 3687
imp 27721 92
imp 27722 92
imp 823 27723
imp 27724 92
imp 27725 92
all 27726
imp 27727 92
imp 27728 92
all 27729
imp 27730 92
imp 3703 1370
all 27732
all 27733
s 12237
+ 27735 0
= 27736 3712
imp 27737 92
all 27738
imp 27739 92
+ 3717 12237
= 20 27741
imp 27742 92
all 27743
imp 27744 92
imp 27745 92
imp 27740 27746
imp 27747 92
imp 27748 92
imp 27734 27749
imp 27750 92
imp 27751 92
imp 823 27752
imp 27753 92
imp 27754 92
all 27755
imp 27756 92
imp 27757 92
all 27758
imp 27759 92
imp 27731 27760
spec 1348 0 5550
spec 1347 54 27762
spec 27761 0 27763
spec 3698 0 5550
mp 3698 27764 27765
gen 27766
mp 3738 27717 27767
intro 27768
= 27736 3673
imp 27770 92
all 27771
imp 27772 92
+ 3678 12237
= 20 27774
imp 27775 92
all 27776
imp 27777 92
imp 27778 92
imp 27773 27779
imp 27780 92
imp 27781 92
imp 27720 27782
imp 27783 92
imp 27784 92
imp 823 27785
imp 27786 92
imp 27787 92
all 27788
imp 27789 92
imp 27790 92
all 27791
imp 27792 92
imp 1397 27793
spec 1347 1 27762
spec 27794 54 27795
spec 862 0 5550
mp 862 27796 27797
subst 27731 58 0 16306 27798
gen 27799
mp 3699 27769 27800
intro 27801
* 1208 1307
= 193 27803
imp 27804 92
all 27805
imp 27806 92
imp 27807 1532
all 27808
all 27809
* 1056 447
s 27811
* 27812 8
s 27813
= 545 27814
imp 27815 92
all 27816
imp 27817 92
* 0 27814
+ 27819 136
= 20 27820
imp 27821 92
all 27822
imp 27823 92
imp 27824 92
imp 27818 27825
imp 27826 92
imp 27827 92
imp 27810 27828
imp 27829 92
imp 27830 92
imp 823 27831
imp 27832 92
imp 27833 92
all 27834
imp 27835 92
imp 27836 92
all 27837
imp 27838 92
imp 1424 27839
all 27840
imp 3659 27841
all 27842
* 1063 1
= 193 27844
imp 27845 92
all 27846
imp 27847 92
imp 27848 1444
all 27849
all 27850
* 733 1
s 27852
* 27853 8
s 27854
= 545 27855
imp 27856 92
all 27857
imp 27858 92
* 0 27855
+ 27860 136
= 20 27861
imp 27862 92
all 27863
imp 27864 92
imp 27865 92
imp 27859 27866
imp 27867 92
imp 27868 92
imp 27851 27869
imp 27870 92
imp 27871 92
imp 823 27872
imp 27873 92
imp 27874 92
all 27875
imp 27876 92
imp 27877 92
all 27878
imp 27879 92
imp 1397 27880
all 27881
ind 3659
* 1208 1
= 193 27884
imp 27885 92
all 27886
imp 27887 92
imp 27888 1532
all 27889
all 27890
* 1056 1
s 27892
* 27893 8
s 27894
= 545 27895
imp 27896 92
all 27897
imp 27898 92
* 0 27895
+ 27900 136
= 20 27901
imp 27902 92
all 27903
imp 27904 92
imp 27905 92
imp 27899 27906
imp 27907 92
imp 27908 92
imp 27891 27909
imp 27910 92
imp 27911 92
imp 823 27912
imp 27913 92
imp 27914 92
all 27915
imp 27916 92
imp 27917 92
all 27918
imp 27919 92
imp 827 1291
all 27921
all 27922
imp 27923 1386
imp 27924 92
imp 27925 92
imp 823 27926
imp 27927 92
imp 27928 92
all 27929
imp 27930 92
imp 27931 92
all 27932
imp 27933 92
imp 27934 325
spec 1399 8 5550
spec 27935 0 27936
mp 1397 27937 5550
subst 425 0 54 27938 10059
imp 1055 1532
all 27940
all 27941
imp 27942 3427
imp 27943 92
imp 27944 92
imp 823 27945
imp 27946 92
imp 27947 92
all 27948
imp 27949 92
imp 27950 92
all 27951
imp 27952 92
= 0 18263
refl 14113
law 27955
subst 27954 14113 1 14115 27956
spec 862 136 5550
subst 27953 1 14113 27957 27958
subst 27920 54 0 27939 27959
intro 27960
gen 27961
mp 27882 27883 27962
imp 1689 1532
all 27964
all 27965
imp 27966 1708
imp 27967 92
imp 27968 92
imp 823 27969
imp 27970 92
imp 27971 92
all 27972
imp 27973 92
imp 27974 92
all 27975
imp 27976 92
= 8 10521
imp 27978 92
imp 27977 27979
imp 27980 92
imp 27981 92
all 27982
imp 27983 92
imp 3361 27984
imp 1311 1532
all 27986
all 27987
imp 27988 1413
imp 27989 92
imp 27990 92
imp 823 27991
imp 27992 92
imp 27993 92
all 27994
imp 27995 92
imp 27996 92
all 27997
imp 27998 92
s 10533
+ 28000 0
= 28001 833
imp 28002 92
all 28003
imp 28004 92
+ 838 10533
= 151 28006
imp 28007 92
all 28008
imp 28009 92
imp 28010 92
imp 28005 28011
imp 28012 92
imp 303 28013
imp 1428 28014
all 28015
all 28016
imp 28017 1463
imp 28018 92
imp 28019 92
imp 823 28020
imp 28021 92
imp 28022 92
all 28023
imp 28024 92
imp 28025 92
all 28026
imp 28027 92
= 8 10622
imp 28029 92
imp 28028 28030
imp 28031 92
imp 28032 92
all 28033
imp 28034 92
imp 27999 28035
all 28036
spec 1485 20 5550
spec 28037 8 28038
spec 27985 0 28039
mp 1424 28040 5550
* 1241 1658
= 193 28042
imp 28043 92
all 28044
imp 28045 92
imp 28046 28014
all 28047
all 28048
* 1063 734
s 28050
* 28051 8
s 28052
= 448 28053
imp 28054 92
all 28055
imp 28056 92
* 0 28053
+ 28058 151
= 20 28059
imp 28060 92
all 28061
imp 28062 92
imp 28063 92
imp 28057 28064
imp 28065 92
imp 28066 92
imp 28049 28067
imp 28068 92
imp 28069 92
imp 823 28070
imp 28071 92
imp 28072 92
all 28073
imp 28074 92
imp 28075 92
all 28076
imp 28077 92
* 1598 1623
= 193 28079
imp 28080 92
all 28081
imp 28082 92
* 8 1820
s 28084
+ 28085 0
= 28086 833
imp 28087 92
all 28088
imp 28089 92
+ 838 28084
= 151 28091
imp 28092 92
all 28093
imp 28094 92
imp 28095 92
imp 28090 28096
imp 28097 92
imp 303 28098
imp 28083 28099
all 28100
all 28101
s 27803
* 28103 8
s 28104
= 545 28105
imp 28106 92
all 28107
imp 28108 92
* 0 28105
+ 28110 136
= 20 28111
imp 28112 92
all 28113
imp 28114 92
imp 28115 92
imp 28109 28116
imp 28117 92
imp 28118 92
imp 28102 28119
imp 28120 92
imp 28121 92
imp 823 28122
imp 28123 92
imp 28124 92
all 28125
imp 28126 92
imp 28127 92
all 28128
imp 28129 92
subst 580 8 1475 5550 11713
imp 1055 28099
all 28132
all 28133
s 17423
+ 28135 0
= 28136 3413
imp 28137 92
all 28138
imp 28139 92
+ 3418 17423
= 20 28141
imp 28142 92
all 28143
imp 28144 92
imp 28145 92
imp 28140 28146
imp 28147 92
imp 28148 92
imp 28134 28149
imp 28150 92
imp 28151 92
imp 823 28152
imp 28153 92
imp 28154 92
all 28155
imp 28156 92
imp 28157 92
all 28158
imp 28159 92
+ 170 151
* 151 192
+ 1555 733
= 28163 0
+ 4721 151
* 733 261
= 0 28166
= 28166 0
* 151 16196
* 733 12230
= 28170 0
+ 151 4721
spec 11153 4721 11154
+ 17316 170
* 733 54
+ 28175 1555
= 28176 0
+ 151 170
+ 733 1555
= 28179 2916
refl 28178
law 28181
subst 28180 170 4721 17710 28182
+ 0 1555
= 28176 28184
spec 56 151 5550
refl 28174
law 28187
subst 28185 17316 151 28186 28188
subst 28177 28178 28172 28183 28189
* 733 255
+ 28175 4536
= 28191 28192
* 1056 11
+ 17573 7703
= 28194 28195
all 28196
spec 77 151 5550
spec 28197 54 28198
spec 28193 20 28199
subst 28171 28174 28172 28190 28200
subst 28171 28172 28165 28173 28201
= 28166 4536
refl 28162
law 28204
subst 28203 192 16196 24233 28205
subst 28168 28169 28165 28202 28206
subst 28167 28162 28165 28207 28205
= 28163 11152
refl 28161
law 28210
subst 28209 170 4721 17710 28211
subst 28164 28165 28162 28208 28212
imp 1654 28014
all 28214
all 28215
= 2910 1660
imp 28217 92
all 28218
imp 28219 92
+ 1665 1056
= 20 28221
imp 28222 92
all 28223
imp 28224 92
imp 28225 92
imp 28220 28226
imp 28227 92
imp 28228 92
imp 28216 28229
imp 28230 92
imp 28231 92
imp 823 28232
imp 28233 92
imp 28234 92
all 28235
imp 28236 92
imp 28237 92
all 28238
imp 28239 92
imp 1602 28099
all 28241
all 28242
imp 28243 13727
imp 28244 92
imp 28245 92
imp 823 28246
imp 28247 92
imp 28248 92
all 28249
imp 28250 92
imp 28251 92
all 28252
imp 28253 92
* 1598 1208
+ 28255 1598
= 193 28256
imp 28257 92
all 28258
imp 28259 92
imp 28260 28099
all 28261
all 28262
+ 3621 1208
s 28264
* 28265 8
s 28266
= 22350 28267
imp 28268 92
all 28269
imp 28270 92
* 0 28267
+ 28272 758
= 20 28273
imp 28274 92
all 28275
imp 28276 92
imp 28277 92
imp 28271 28278
imp 28279 92
imp 28280 92
imp 28263 28281
imp 28282 92
imp 28283 92
imp 823 28284
imp 28285 92
imp 28286 92
all 28287
imp 28288 92
imp 28289 92
all 28290
imp 28291 92
imp 28254 28292
s 10526
+ 28294 0
= 28295 833
imp 28296 92
all 28297
imp 28298 92
+ 838 10526
= 151 28300
imp 28301 92
all 28302
imp 28303 92
imp 28304 92
imp 28299 28305
imp 28306 92
imp 303 28307
imp 1201 28308
all 28309
all 28310
imp 28311 1295
imp 28312 92
imp 28313 92
imp 823 28314
imp 28315 92
imp 28316 92
all 28317
imp 28318 92
imp 28319 92
all 28320
imp 28321 92
* 1820 1241
+ 28323 1056
= 193 28324
imp 28325 92
all 28326
imp 28327 92
imp 28328 28308
all 28329
all 28330
* 1241 1063
+ 28332 151
s 28333
* 28334 8
s 28335
= 1557 28336
imp 28337 92
all 28338
imp 28339 92
* 0 28336
+ 28341 1555
= 20 28342
imp 28343 92
all 28344
imp 28345 92
imp 28346 92
imp 28340 28347
imp 28348 92
imp 28349 92
imp 28331 28350
imp 28351 92
imp 28352 92
imp 823 28353
imp 28354 92
imp 28355 92
all 28356
imp 28357 92
imp 28358 92
all 28359
imp 28360 92
imp 28322 28361
all 28362
= 193 28332
imp 28364 92
all 28365
imp 28366 92
imp 28367 28014
all 28368
all 28369
* 1063 733
s 28371
* 28372 8
s 28373
= 545 28374
imp 28375 92
all 28376
imp 28377 92
* 0 28374
+ 28379 136
= 20 28380
imp 28381 92
all 28382
imp 28383 92
imp 28384 92
imp 28378 28385
imp 28386 92
imp 28387 92
imp 28370 28388
imp 28389 92
imp 28390 92
imp 823 28391
imp 28392 92
imp 28393 92
all 28394
imp 28395 92
imp 28396 92
all 28397
imp 28398 92
= 193 28255
imp 28400 92
all 28401
imp 28402 92
imp 28403 28099
all 28404
all 28405
s 3621
* 28407 8
s 28408
= 545 28409
imp 28410 92
all 28411
imp 28412 92
* 0 28409
+ 28414 136
= 20 28415
imp 28416 92
all 28417
imp 28418 92
imp 28419 92
imp 28413 28420
imp 28421 92
imp 28422 92
imp 28406 28423
imp 28424 92
imp 28425 92
imp 823 28426
imp 28427 92
imp 28428 92
all 28429
imp 28430 92
imp 28431 92
all 28432
imp 28433 92
* 8 1904
s 28435
+ 28436 0
= 28437 833
imp 28438 92
all 28439
imp 28440 92
+ 838 28435
= 151 28442
imp 28443 92
all 28444
imp 28445 92
imp 28446 92
imp 28441 28447
imp 28448 92
imp 303 28449
imp 1201 28450
all 28451
all 28452
imp 28453 1295
imp 28454 92
imp 28455 92
imp 823 28456
imp 28457 92
imp 28458 92
all 28459
imp 28460 92
imp 28461 92
all 28462
imp 28463 92
* 1941 1598
+ 28465 1056
= 193 28466
imp 28467 92
all 28468
imp 28469 92
imp 28470 28450
all 28471
all 28472
+ 28255 151
s 28474
* 28475 8
s 28476
= 1557 28477
imp 28478 92
all 28479
imp 28480 92
* 0 28477
+ 28482 1555
= 20 28483
imp 28484 92
all 28485
imp 28486 92
imp 28487 92
imp 28481 28488
imp 28489 92
imp 28490 92
imp 28473 28491
imp 28492 92
imp 28493 92
imp 823 28494
imp 28495 92
imp 28496 92
all 28497
imp 28498 92
imp 28499 92
all 28500
imp 28501 92
imp 28464 28502
all 28503
all 28504
imp 28434 28505
* 8 1933
s 28507
+ 28508 0
= 28509 833
imp 28510 92
all 28511
imp 28512 92
+ 838 28507
= 151 28514
imp 28515 92
all 28516
imp 28517 92
imp 28518 92
imp 28513 28519
imp 28520 92
imp 303 28521
imp 1201 28522
all 28523
all 28524
imp 28525 1295
imp 28526 92
imp 28527 92
imp 823 28528
imp 28529 92
imp 28530 92
all 28531
imp 28532 92
imp 28533 92
all 28534
imp 28535 92
imp 1551 28522
all 28537
all 28538
imp 28539 1575
imp 28540 92
imp 28541 92
imp 823 28542
imp 28543 92
imp 28544 92
all 28545
imp 28546 92
imp 28547 92
all 28548
imp 28549 92
imp 28536 28550
all 28551
all 28552
imp 28322 28553
all 28554
spec 1592 733 5550
spec 28555 170 28556
spec 28506 0 28557
imp 27977 28434
spec 28559 0 5550
mp 1474 28560 5550
mp 28399 28558 28561
spec 28363 151 28562
spec 28293 136 28563
mp 28240 28564 5550
subst 28160 28161 28162 28213 28565
subst 28130 1475 8 28131 28566
intro 28567
mp 1476 5550 5550
intro 28569
intro 28570
mp 1478 5550 28571
intro 28572
dne 28573
mp 1476 28568 28574
intro 28575
mp 1474 5550 5550
intro 28577
intro 28578
mp 1478 5550 28579
intro 28580
dne 28581
mp 1474 28576 28582
intro 28583
mp 1479 28584 5550
mp 28078 5550 28585
intro 28586
gen 28587
mp 1481 28041 28588
intro 28589
dne 28590
intro 28591
gen 28592
intro 28593
gen 28594
mp 27843 27963 28595
intro 28596
gen 28597
gen 28598
gen 28599
mp 3664 27802 28600
intro 28601
= 2364 151
imp 28603 92
all 28604
imp 28605 92
imp 28606 630
= 152 734
imp 28608 92
all 28609
imp 28610 92
= 2187 1623
imp 2405 3110
imp 28613 92
imp 28614 92
imp 28612 28615
imp 28616 92
imp 28617 92
all 28618
imp 28619 92
imp 28620 92
all 28621
imp 28622 92
imp 28623 92
all 28624
imp 28625 92
imp 28626 92
all 28627
imp 28628 92
imp 28611 28629
imp 28630 92
imp 28607 28631
imp 28632 92
imp 1654 3525
all 28634
all 28635
imp 28636 5632
imp 28637 92
imp 28638 92
imp 823 28639
imp 28640 92
imp 28641 92
all 28642
imp 28643 92
imp 28644 92
all 28645
imp 28646 92
imp 28647 145
imp 28633 28648
= 23515 733
imp 28650 92
all 28651
imp 28652 92
imp 28653 502
= 2916 1307
imp 28655 92
all 28656
imp 28657 92
= 2921 1828
= 1622 26176
imp 28660 92
all 28661
imp 28662 92
+ 26181 733
= 20 28664
imp 28665 92
all 28666
imp 28667 92
imp 28668 92
imp 28663 28669
imp 28670 92
imp 28671 92
imp 26174 28672
imp 28673 92
imp 28674 92
imp 823 28675
imp 28676 92
imp 28677 92
all 28678
imp 28679 92
imp 28680 92
all 28681
imp 28682 92
imp 28683 27423
imp 28684 92
imp 28685 92
imp 28659 28686
imp 28687 92
imp 28688 92
all 28689
imp 28690 92
imp 28691 92
all 28692
imp 28693 92
imp 28694 92
all 28695
imp 28696 92
imp 28697 92
all 28698
imp 28699 92
imp 28658 28700
imp 28701 92
imp 28654 28702
imp 28703 92
imp 1602 3525
all 28705
all 28706
imp 28707 13727
imp 28708 92
imp 28709 92
imp 823 28710
imp 28711 92
imp 28712 92
all 28713
imp 28714 92
imp 28715 92
all 28716
imp 28717 92
imp 28718 132
imp 28704 28719
all 28720
+ 10960 0
= 28722 136
imp 28723 92
all 28724
imp 28725 92
imp 28726 502
= 137 1658
imp 28728 92
all 28729
imp 28730 92
= 2487 2231
= 1622 26329
imp 28733 92
all 28734
imp 28735 92
+ 26334 733
= 20 28737
imp 28738 92
all 28739
imp 28740 92
imp 28741 92
imp 28736 28742
imp 28743 92
imp 28744 92
imp 26326 28745
imp 28746 92
imp 28747 92
imp 823 28748
imp 28749 92
imp 28750 92
all 28751
imp 28752 92
imp 28753 92
all 28754
imp 28755 92
imp 28756 2539
imp 28757 92
imp 28758 92
imp 28732 28759
imp 28760 92
imp 28761 92
all 28762
imp 28763 92
imp 28764 92
all 28765
imp 28766 92
imp 28767 92
all 28768
imp 28769 92
imp 28770 92
all 28771
imp 28772 92
imp 28731 28773
imp 28774 92
imp 28727 28775
imp 28776 92
imp 1824 3525
all 28778
all 28779
imp 28780 13820
imp 28781 92
imp 28782 92
imp 823 28783
imp 28784 92
imp 28785 92
all 28786
imp 28787 92
imp 28788 92
all 28789
imp 28790 92
imp 28791 132
imp 28777 28792
all 28793
all 28794
spec 3544 136 5550
spec 28795 20 28796
spec 28721 8 28797
spec 28649 0 28798
imp 639 630
= 2187 151
imp 2043 3110
imp 28802 92
imp 28803 92
imp 28801 28804
imp 28805 92
imp 28806 92
all 28807
imp 28808 92
imp 28809 92
all 28810
imp 28811 92
imp 28812 92
all 28813
imp 28814 92
imp 28815 92
all 28816
imp 28817 92
imp 1154 28818
imp 28819 92
imp 28800 28820
imp 28821 92
subst 5279 261 12230 12279 22115
subst 12264 12230 261 28823 12262
subst 28822 12258 261 28824 5550
mp 3509 28799 28825
mp 3539 28826 5550
intro 28827
intro 28828
gen 28829
gen 28830
gen 28831
gen 28832
mp 3620 28602 28833
intro 28834
s 1318
+ 28836 0
= 28837 136
imp 28838 92
all 28839
imp 28840 92
imp 28841 502
= 137 1318
imp 28843 92
all 28844
imp 28845 92
= 2487 10960
= 193 21398
imp 28848 92
all 28849
imp 28850 92
imp 28851 1618
all 28852
all 28853
s 2307
* 28855 8
s 28856
= 1622 28857
imp 28858 92
all 28859
imp 28860 92
* 0 28857
+ 28862 733
= 20 28863
imp 28864 92
all 28865
imp 28866 92
imp 28867 92
imp 28861 28868
imp 28869 92
imp 28870 92
imp 28854 28871
imp 28872 92
imp 28873 92
imp 823 28874
imp 28875 92
imp 28876 92
all 28877
imp 28878 92
imp 28879 92
all 28880
imp 28881 92
imp 28882 2539
imp 28883 92
imp 28884 92
imp 28847 28885
imp 28886 92
imp 28887 92
all 28888
imp 28889 92
imp 28890 92
all 28891
imp 28892 92
imp 28893 92
all 28894
imp 28895 92
imp 28896 92
all 28897
imp 28898 92
imp 28846 28899
imp 28900 92
imp 28842 28901
imp 28902 92
imp 22663 3525
all 28904
all 28905
imp 20469 92
imp 28906 28907
imp 28908 92
imp 28909 92
imp 823 28910
imp 28911 92
imp 28912 92
all 28913
imp 28914 92
imp 28915 92
all 28916
imp 28917 92
imp 28918 132
imp 28903 28919
all 28920
all 28921
all 28922
imp 3544 28923
all 28924
imp 4792 502
= 2487 54
imp 3668 1618
all 28928
all 28929
= 1622 3673
imp 28931 92
all 28932
imp 28933 92
+ 3678 733
= 20 28935
imp 28936 92
all 28937
imp 28938 92
imp 28939 92
imp 28934 28940
imp 28941 92
imp 28942 92
imp 28930 28943
imp 28944 92
imp 28945 92
imp 823 28946
imp 28947 92
imp 28948 92
all 28949
imp 28950 92
imp 28951 92
all 28952
imp 28953 92
imp 28954 2539
imp 28955 92
imp 28956 92
imp 28927 28957
imp 28958 92
imp 28959 92
all 28960
imp 28961 92
imp 28962 92
all 28963
imp 28964 92
imp 28965 92
all 28966
imp 28967 92
imp 28968 92
all 28969
imp 28970 92
imp 21916 28971
imp 28972 92
imp 28926 28973
imp 28974 92
imp 827 3525
all 28976
all 28977
imp 28978 1386
imp 28979 92
imp 28980 92
imp 823 28981
imp 28982 92
imp 28983 92
all 28984
imp 28985 92
imp 28986 92
all 28987
imp 28988 92
imp 28989 132
imp 28975 28990
all 28991
all 28992
all 28993
ind 3544
imp 511 145
imp 21916 28996
spec 5549 54 5551
spec 28997 0 28998
imp 1428 3409
all 29000
all 29001
= 316 1449
imp 29003 92
all 29004
imp 29005 92
+ 1454 54
= 20 29007
imp 29008 92
all 29009
imp 29010 92
imp 29011 92
imp 29006 29012
imp 29013 92
imp 29014 92
imp 29002 29015
imp 29016 92
imp 29017 92
imp 823 29018
imp 29019 92
imp 29020 92
all 29021
imp 29022 92
imp 29023 92
all 29024
imp 29025 92
imp 9107 630
= 152 54
imp 29028 92
all 29029
imp 29030 92
= 2187 54
imp 28954 3110
imp 29033 92
imp 29034 92
imp 29032 29035
imp 29036 92
imp 29037 92
all 29038
imp 29039 92
imp 29040 92
all 29041
imp 29042 92
imp 29043 92
all 29044
imp 29045 92
imp 29046 92
all 29047
imp 29048 92
imp 29031 29049
imp 29050 92
imp 29027 29051
imp 29052 92
imp 1689 3409
all 29054
all 29055
imp 29056 1708
imp 29057 92
imp 29058 92
imp 823 29059
imp 29060 92
imp 29061 92
all 29062
imp 29063 92
imp 29064 92
all 29065
imp 29066 92
imp 29067 145
imp 29053 29068
imp 4894 502
= 2916 54
imp 29071 92
all 29072
imp 29073 92
= 2921 54
imp 28954 27423
imp 29076 92
imp 29077 92
imp 29075 29078
imp 29079 92
imp 29080 92
all 29081
imp 29082 92
imp 29083 92
all 29084
imp 29085 92
imp 29086 92
all 29087
imp 29088 92
imp 29089 92
all 29090
imp 29091 92
imp 29074 29092
imp 29093 92
imp 29070 29094
imp 29095 92
imp 1654 3409
all 29097
all 29098
imp 29099 5632
imp 29100 92
imp 29101 92
imp 823 29102
imp 29103 92
imp 29104 92
all 29105
imp 29106 92
imp 29107 92
all 29108
imp 29109 92
imp 29110 132
imp 29096 29111
all 29112
imp 29002 1463
imp 29114 92
imp 29115 92
imp 823 29116
imp 29117 92
imp 29118 92
all 29119
imp 29120 92
imp 29121 92
all 29122
imp 29123 92
imp 29124 132
imp 28975 29125
all 29126
all 29127
spec 3392 54 5550
spec 29128 20 29129
spec 29113 8 29130
spec 29069 54 29131
mp 28975 29132 5550
spec 3438 20 5550
mp 29026 29133 29134
mp 9509 28999 29135
imp 12877 511
spec 134 54 5550
spec 29137 0 29138
imp 28989 325
spec 1399 315 5550
spec 29140 0 29141
mp 28989 29142 5550
subst 425 0 54 29143 10059
mp 12877 29139 29144
mp 511 29136 29145
intro 29146
intro 29147
gen 29148
gen 29149
gen 29150
mp 28994 28995 29151
= 8 27696
imp 29153 92
imp 28647 29154
imp 29155 92
imp 29156 92
all 29157
imp 20720 3525
all 29159
all 29160
imp 29161 22682
imp 29162 92
imp 29163 92
imp 823 29164
imp 29165 92
imp 29166 92
all 29167
imp 29168 92
imp 29169 92
all 29170
imp 29171 92
imp 28718 29154
imp 29173 92
imp 29174 92
all 29175
imp 29176 92
imp 29172 29177
imp 1311 3525
all 29179
all 29180
imp 29181 1413
imp 29182 92
imp 29183 92
imp 823 29184
imp 29185 92
imp 29186 92
all 29187
imp 29188 92
imp 29189 92
all 29190
imp 29191 92
imp 1428 3525
all 29193
all 29194
imp 29195 1463
imp 29196 92
imp 29197 92
imp 823 29198
imp 29199 92
imp 29200 92
all 29201
imp 29202 92
imp 29203 92
all 29204
imp 29205 92
imp 29206 29154
imp 29207 92
imp 29208 92
all 29209
imp 29210 92
imp 29192 29211
all 29212
spec 1485 315 5550
spec 29213 136 29214
spec 29178 0 29215
mp 28918 29216 5550
= 28722 20
imp 29218 92
all 29219
imp 29220 92
imp 29221 215
= 28 1658
imp 29223 92
all 29224
imp 29225 92
= 1818 2231
imp 28756 2455
imp 29228 92
imp 29229 92
imp 29227 29230
imp 29231 92
imp 29232 92
all 29233
imp 29234 92
imp 29235 92
all 29236
imp 29237 92
imp 29238 92
all 29239
imp 29240 92
imp 29241 92
all 29242
imp 29243 92
imp 29226 29244
imp 29245 92
imp 29222 29246
imp 29247 92
imp 29248 92
all 29249
+ 20733 0
= 29251 20
imp 29252 92
all 29253
imp 29254 92
imp 29255 215
= 28 1623
imp 29257 92
all 29258
imp 29259 92
= 1818 2196
= 1622 26486
imp 29262 92
all 29263
imp 29264 92
+ 26491 733
= 20 29266
imp 29267 92
all 29268
imp 29269 92
imp 29270 92
imp 29265 29271
imp 29272 92
imp 29273 92
imp 26483 29274
imp 29275 92
imp 29276 92
imp 823 29277
imp 29278 92
imp 29279 92
all 29280
imp 29281 92
imp 29282 92
all 29283
imp 29284 92
imp 29285 2455
imp 29286 92
imp 29287 92
imp 29261 29288
imp 29289 92
imp 29290 92
all 29291
imp 29292 92
imp 29293 92
all 29294
imp 29295 92
imp 29296 92
all 29297
imp 29298 92
imp 29299 92
all 29300
imp 29301 92
imp 29260 29302
imp 29303 92
imp 29256 29304
imp 29305 92
imp 29306 92
all 29307
imp 29308 92
spec 2757 734 5550
spec 29309 0 29310
= 29251 261
imp 29312 92
all 29313
imp 29314 92
imp 29315 215
= 2628 2196
imp 29285 2667
imp 29318 92
imp 29319 92
imp 29317 29320
imp 29321 92
imp 29322 92
all 29323
imp 29324 92
imp 29325 92
all 29326
imp 29327 92
imp 29328 92
all 29329
imp 29330 92
imp 29331 92
all 29332
imp 29333 92
imp 4377 29334
imp 29335 92
imp 29316 29336
imp 29337 92
imp 29338 92
all 29339
+ 2637 0
= 29341 20
imp 29342 92
all 29343
imp 29344 92
imp 29345 215
= 28 1828
imp 29347 92
all 29348
imp 29349 92
= 1818 1942
= 1622 26641
imp 29352 92
all 29353
imp 29354 92
+ 26646 733
= 20 29356
imp 29357 92
all 29358
imp 29359 92
imp 29360 92
imp 29355 29361
imp 29362 92
imp 29363 92
imp 26638 29364
imp 29365 92
imp 29366 92
imp 823 29367
imp 29368 92
imp 29369 92
all 29370
imp 29371 92
imp 29372 92
all 29373
imp 29374 92
imp 29375 2455
imp 29376 92
imp 29377 92
imp 29351 29378
imp 29379 92
imp 29380 92
all 29381
imp 29382 92
imp 29383 92
all 29384
imp 29385 92
imp 29386 92
all 29387
imp 29388 92
imp 29389 92
all 29390
imp 29391 92
imp 29350 29392
imp 29393 92
imp 29346 29394
imp 29395 92
imp 29396 92
all 29397
imp 29398 92
spec 2757 1307 5550
spec 29399 9 29400
= 1889 733
imp 29402 92
all 29403
imp 29404 92
= 29251 136
imp 29406 92
all 29407
imp 29408 92
imp 29409 502
= 137 1623
imp 29411 92
all 29412
imp 29413 92
= 2487 2196
imp 29285 2539
imp 29416 92
imp 29417 92
imp 29415 29418
imp 29419 92
imp 29420 92
all 29421
imp 29422 92
imp 29423 92
all 29424
imp 29425 92
imp 29426 92
all 29427
imp 29428 92
imp 29429 92
all 29430
imp 29431 92
imp 29414 29432
imp 29433 92
imp 29410 29434
imp 29435 92
s 20733
+ 29437 0
= 29438 261
imp 29439 92
all 29440
imp 29441 92
imp 29442 13539
= 545 20733
imp 29444 92
all 29445
imp 29446 92
= 2628 2378
s 6642
= 193 29449
imp 29450 92
all 29451
imp 29452 92
imp 29453 1618
all 29454
all 29455
s 26484
* 29457 8
s 29458
= 1622 29459
imp 29460 92
all 29461
imp 29462 92
* 0 29459
+ 29464 733
= 20 29465
imp 29466 92
all 29467
imp 29468 92
imp 29469 92
imp 29463 29470
imp 29471 92
imp 29472 92
imp 29456 29473
imp 29474 92
imp 29475 92
imp 823 29476
imp 29477 92
imp 29478 92
all 29479
imp 29480 92
imp 29481 92
all 29482
imp 29483 92
imp 2664 13571
imp 29485 92
imp 29486 92
imp 29484 29487
imp 29488 92
imp 29489 92
imp 29448 29490
imp 29491 92
imp 29492 92
all 29493
imp 29494 92
imp 29495 92
all 29496
imp 29497 92
imp 29498 92
all 29499
imp 29500 92
imp 29501 92
all 29502
imp 29503 92
imp 29447 29504
imp 29505 92
imp 29443 29506
imp 29507 92
s 2637
+ 29509 0
= 29510 447
imp 29511 92
all 29512
imp 29513 92
imp 29514 13632
= 448 2637
imp 29516 92
all 29517
imp 29518 92
= 2298 21398
s 6803
= 193 29521
imp 29522 92
all 29523
imp 29524 92
imp 29525 1618
all 29526
all 29527
s 26639
* 29529 8
s 29530
= 1622 29531
imp 29532 92
all 29533
imp 29534 92
* 0 29531
+ 29536 733
= 20 29537
imp 29538 92
all 29539
imp 29540 92
imp 29541 92
imp 29535 29542
imp 29543 92
imp 29544 92
imp 29528 29545
imp 29546 92
imp 29547 92
imp 823 29548
imp 29549 92
imp 29550 92
all 29551
imp 29552 92
imp 29553 92
all 29554
imp 29555 92
imp 2334 13664
imp 29557 92
imp 29558 92
imp 29556 29559
imp 29560 92
imp 29561 92
imp 29520 29562
imp 29563 92
imp 29564 92
all 29565
imp 29566 92
imp 29567 92
all 29568
imp 29569 92
imp 29570 92
all 29571
imp 29572 92
imp 29573 92
all 29574
imp 29575 92
imp 29519 29576
imp 29577 92
imp 29515 29578
imp 29579 92
= 29341 151
imp 29581 92
all 29582
imp 29583 92
imp 29584 630
= 2187 1942
imp 29375 3110
imp 29587 92
imp 29588 92
imp 29586 29589
imp 29590 92
imp 29591 92
all 29592
imp 29593 92
imp 29594 92
all 29595
imp 29596 92
imp 29597 92
all 29598
imp 29599 92
imp 29600 92
all 29601
imp 29602 92
imp 26551 29603
imp 29604 92
imp 29585 29605
imp 29606 92
= 29341 447
imp 29608 92
all 29609
imp 29610 92
imp 29611 215
= 448 1828
imp 29613 92
all 29614
imp 29615 92
= 2298 1942
imp 29375 2341
imp 29618 92
imp 29619 92
imp 29617 29620
imp 29621 92
imp 29622 92
all 29623
imp 29624 92
imp 29625 92
all 29626
imp 29627 92
imp 29628 92
all 29629
imp 29630 92
imp 29631 92
all 29632
imp 29633 92
imp 29616 29634
imp 29635 92
imp 29612 29636
imp 29637 92
= 1056 28
imp 29638 29639
imp 29607 29640
imp 29580 29641
+ 28855 0
= 29643 734
imp 29644 92
all 29645
imp 29646 92
imp 29647 13750
= 1622 2307
imp 29649 92
all 29650
imp 29651 92
= 25970 26327
s 6952
= 193 29654
imp 29655 92
all 29656
imp 29657 92
imp 29658 1618
all 29659
all 29660
s 29449
* 29662 8
s 29663
= 1622 29664
imp 29665 92
all 29666
imp 29667 92
* 0 29664
+ 29669 733
= 20 29670
imp 29671 92
all 29672
imp 29673 92
imp 29674 92
imp 29668 29675
imp 29676 92
imp 29677 92
imp 29661 29678
imp 29679 92
imp 29680 92
imp 823 29681
imp 29682 92
imp 29683 92
all 29684
imp 29685 92
imp 29686 92
all 29687
imp 29688 92
imp 26033 13782
imp 29690 92
imp 29691 92
imp 29689 29692
imp 29693 92
imp 29694 92
imp 29653 29695
imp 29696 92
imp 29697 92
all 29698
imp 29699 92
imp 29700 92
all 29701
imp 29702 92
imp 29703 92
all 29704
imp 29705 92
imp 29706 92
all 29707
imp 29708 92
imp 29652 29709
imp 29710 92
imp 29648 29711
imp 29712 92
+ 2307 0
= 29714 733
imp 29715 92
all 29716
imp 29717 92
imp 29718 502
= 2916 2231
imp 29720 92
all 29721
imp 29722 92
= 2921 1905
= 193 6952
imp 29725 92
all 29726
imp 29727 92
imp 29728 1618
all 29729
all 29730
* 29449 8
s 29732
= 1622 29733
imp 29734 92
all 29735
imp 29736 92
* 0 29733
+ 29738 733
= 20 29739
imp 29740 92
all 29741
imp 29742 92
imp 29743 92
imp 29737 29744
imp 29745 92
imp 29746 92
imp 29731 29747
imp 29748 92
imp 29749 92
imp 823 29750
imp 29751 92
imp 29752 92
all 29753
imp 29754 92
imp 29755 92
all 29756
imp 29757 92
imp 29758 27423
imp 29759 92
imp 29760 92
imp 29724 29761
imp 29762 92
imp 29763 92
all 29764
imp 29765 92
imp 29766 92
all 29767
imp 29768 92
imp 29769 92
all 29770
imp 29771 92
imp 29772 92
all 29773
imp 29774 92
imp 29723 29775
imp 29776 92
imp 29719 29777
imp 29778 92
= 29714 734
imp 29780 92
all 29781
imp 29782 92
imp 29783 215
= 1622 2231
imp 29785 92
all 29786
imp 29787 92
= 25970 1905
imp 29758 26036
imp 29790 92
imp 29791 92
imp 29789 29792
imp 29793 92
imp 29794 92
all 29795
imp 29796 92
imp 29797 92
all 29798
imp 29799 92
imp 29800 92
all 29801
imp 29802 92
imp 29803 92
all 29804
imp 29805 92
imp 29788 29806
imp 29807 92
imp 29784 29808
imp 29809 92
= 1063 11
imp 29810 29811
imp 29779 29812
imp 29713 29813
all 29814
s 2378
+ 29816 0
= 29817 1307
imp 29818 92
all 29819
imp 29820 92
imp 29821 630
= 2910 2378
imp 29823 92
all 29824
imp 29825 92
= 26133 26484
s 7102
= 193 29828
imp 29829 92
all 29830
imp 29831 92
imp 29832 1618
all 29833
all 29834
s 29521
* 29836 8
s 29837
= 1622 29838
imp 29839 92
all 29840
imp 29841 92
* 0 29838
+ 29843 733
= 20 29844
imp 29845 92
all 29846
imp 29847 92
imp 29848 92
imp 29842 29849
imp 29850 92
imp 29851 92
imp 29835 29852
imp 29853 92
imp 29854 92
imp 823 29855
imp 29856 92
imp 29857 92
all 29858
imp 29859 92
imp 29860 92
all 29861
imp 29862 92
imp 26201 3107
imp 29864 92
imp 29865 92
imp 29863 29866
imp 29867 92
imp 29868 92
imp 29827 29869
imp 29870 92
imp 29871 92
all 29872
imp 29873 92
imp 29874 92
all 29875
imp 29876 92
imp 29877 92
all 29878
imp 29879 92
imp 29880 92
all 29881
imp 29882 92
imp 29826 29883
imp 29884 92
imp 29822 29885
imp 29886 92
+ 2378 0
= 29888 1056
imp 29889 92
all 29890
imp 29891 92
imp 29892 502
= 1889 2196
imp 29894 92
all 29895
imp 29896 92
= 1894 6278
= 193 7102
imp 29899 92
all 29900
imp 29901 92
imp 29902 1618
all 29903
all 29904
* 29521 8
s 29906
= 1622 29907
imp 29908 92
all 29909
imp 29910 92
* 0 29907
+ 29912 733
= 20 29913
imp 29914 92
all 29915
imp 29916 92
imp 29917 92
imp 29911 29918
imp 29919 92
imp 29920 92
imp 29905 29921
imp 29922 92
imp 29923 92
imp 823 29924
imp 29925 92
imp 29926 92
all 29927
imp 29928 92
imp 29929 92
all 29930
imp 29931 92
imp 29932 27184
imp 29933 92
imp 29934 92
imp 29898 29935
imp 29936 92
imp 29937 92
all 29938
imp 29939 92
imp 29940 92
all 29941
imp 29942 92
imp 29943 92
all 29944
imp 29945 92
imp 29946 92
all 29947
imp 29948 92
imp 29897 29949
imp 29950 92
imp 29893 29951
imp 29952 92
= 29888 1307
imp 29954 92
all 29955
imp 29956 92
imp 29957 215
= 2910 2196
imp 29959 92
all 29960
imp 29961 92
= 26133 6278
imp 29932 26204
imp 29964 92
imp 29965 92
imp 29963 29966
imp 29967 92
imp 29968 92
all 29969
imp 29970 92
imp 29971 92
all 29972
imp 29973 92
imp 29974 92
all 29975
imp 29976 92
imp 29977 92
all 29978
imp 29979 92
imp 29962 29980
imp 29981 92
imp 29958 29982
imp 29983 92
imp 29984 3465
imp 29953 29985
imp 29887 29986
all 29987
all 29988
s 21398
+ 29990 0
= 29991 447
imp 29992 92
all 29993
imp 29994 92
imp 29995 630
= 448 21398
imp 29997 92
all 29998
imp 29999 92
= 2298 26639
s 6908
s 30002
= 193 30003
imp 30004 92
all 30005
imp 30006 92
imp 30007 1618
all 30008
all 30009
s 29654
* 30011 8
s 30012
= 1622 30013
imp 30014 92
all 30015
imp 30016 92
* 0 30013
+ 30018 733
= 20 30019
imp 30020 92
all 30021
imp 30022 92
imp 30023 92
imp 30017 30024
imp 30025 92
imp 30026 92
imp 30010 30027
imp 30028 92
imp 30029 92
imp 823 30030
imp 30031 92
imp 30032 92
all 30033
imp 30034 92
imp 30035 92
all 30036
imp 30037 92
imp 30038 3443
imp 30039 92
imp 30040 92
imp 30001 30041
imp 30042 92
imp 30043 92
all 30044
imp 30045 92
imp 30046 92
all 30047
imp 30048 92
imp 30049 92
all 30050
imp 30051 92
imp 30052 92
all 30053
imp 30054 92
imp 30000 30055
imp 30056 92
imp 29996 30057
imp 30058 92
+ 21398 0
= 30060 151
imp 30061 92
all 30062
imp 30063 92
imp 30064 502
= 152 1942
imp 30066 92
all 30067
imp 30068 92
= 2187 6477
= 193 30002
imp 30071 92
all 30072
imp 30073 92
imp 30074 1618
all 30075
all 30076
* 29654 8
s 30078
= 1622 30079
imp 30080 92
all 30081
imp 30082 92
* 0 30079
+ 30084 733
= 20 30085
imp 30086 92
all 30087
imp 30088 92
imp 30089 92
imp 30083 30090
imp 30091 92
imp 30092 92
imp 30077 30093
imp 30094 92
imp 30095 92
imp 823 30096
imp 30097 92
imp 30098 92
all 30099
imp 30100 92
imp 30101 92
all 30102
imp 30103 92
imp 30104 2267
imp 30105 92
imp 30106 92
imp 30070 30107
imp 30108 92
imp 30109 92
all 30110
imp 30111 92
imp 30112 92
all 30113
imp 30114 92
imp 30115 92
all 30116
imp 30117 92
imp 30118 92
all 30119
imp 30120 92
imp 30069 30121
imp 30122 92
imp 30065 30123
imp 30124 92
= 30060 447
imp 30126 92
all 30127
imp 30128 92
imp 30129 215
= 448 1942
imp 30131 92
all 30132
imp 30133 92
= 2298 6477
imp 30104 2341
imp 30136 92
imp 30137 92
imp 30135 30138
imp 30139 92
imp 30140 92
all 30141
imp 30142 92
imp 30143 92
all 30144
imp 30145 92
imp 30146 92
all 30147
imp 30148 92
imp 30149 92
all 30150
imp 30151 92
imp 30134 30152
imp 30153 92
imp 30130 30154
imp 30155 92
imp 30156 3465
imp 30125 30157
imp 30059 30158
all 30159
all 30160
all 30161
spec 3472 1658 5550
spec 30162 20 30163
spec 29989 733 30164
spec 29815 8 30165
spec 29642 0 30166
= 29510 8
imp 30168 92
all 30169
imp 30170 92
imp 30171 13632
= 11 2637
imp 30173 92
all 30174
imp 30175 92
= 1596 21398
imp 1685 13664
imp 30178 92
imp 30179 92
imp 29556 30180
imp 30181 92
imp 30182 92
imp 30177 30183
imp 30184 92
imp 30185 92
all 30186
imp 30187 92
imp 30188 92
all 30189
imp 30190 92
imp 30191 92
all 30192
imp 30193 92
imp 30194 92
all 30195
imp 30196 92
imp 30176 30197
imp 30198 92
imp 30172 30199
imp 30200 92
subst 30201 1056 192 5550 5550
mp 29508 30167 30202
mp 29436 30203 5550
mp 29338 30204 5550
subst 14712 733 11 30205 24271
+ 4364 0
= 30207 8
imp 30208 92
all 30209
imp 30210 92
* 136 315
subst 4895 151 30212 5550 8560
* 151 315
= 22 30214
imp 30215 92
all 30216
imp 30217 92
= 22 21
imp 30219 92
all 30220
imp 30221 92
= 30207 4364
imp 30223 92
all 30224
imp 30225 92
imp 30211 30211
imp 30226 30227
= 19710 20
imp 30229 92
all 30230
imp 30231 92
= 19710 8
imp 30233 92
all 30234
imp 30235 92
imp 132 30236
imp 30232 30237
all 30238
spec 149 11 5550
spec 30239 11 30240
spec 30228 30212 30241
= 11 11
= 21 0
imp 30244 30211
spec 134 11 5550
spec 30245 11 30246
refl 11
law 30248
mp 30243 30247 30249
mp 30222 30242 30250
= 22526 30214
imp 30252 92
all 30253
imp 30254 92
= 22 22515
imp 30256 92
all 30257
imp 30258 92
= 30207 26761
imp 30260 92
all 30261
imp 30262 92
= 26771 8
imp 30264 92
all 30265
imp 30266 92
imp 30267 30211
imp 30263 30268
spec 30239 22510 30240
spec 30269 30212 30270
= 30207 1023
imp 30272 92
all 30273
imp 30274 92
imp 132 30275
imp 11718 30276
= 158 10734
imp 30278 92
all 30279
imp 30280 92
imp 132 30281
imp 11722 30282
all 30283
= 2916 136
imp 30285 92
all 30286
imp 30287 92
+ 4269 0
= 30289 159
imp 30290 92
all 30291
imp 30292 92
imp 132 30293
imp 30288 30294
all 30295
all 30296
spec 168 8 5550
spec 30297 136 30298
spec 30284 0 30299
spec 30277 136 30300
imp 2227 3525
all 30302
all 30303
imp 30304 13609
imp 30305 92
imp 30306 92
imp 823 30307
imp 30308 92
imp 30309 92
all 30310
imp 30311 92
imp 30312 92
all 30313
imp 30314 92
imp 2192 3525
all 30316
all 30317
imp 30318 15111
imp 30319 92
imp 30320 92
imp 823 30321
imp 30322 92
imp 30323 92
all 30324
imp 30325 92
imp 30326 92
all 30327
imp 30328 92
imp 30329 145
imp 29607 30330
imp 1937 3525
all 30332
all 30333
= 545 1944
imp 30335 92
all 30336
imp 30337 92
+ 1949 136
= 20 30339
imp 30340 92
all 30341
imp 30342 92
imp 30343 92
imp 30338 30344
imp 30345 92
imp 30346 92
imp 30334 30347
imp 30348 92
imp 30349 92
imp 823 30350
imp 30351 92
imp 30352 92
all 30353
imp 30354 92
imp 30355 92
all 30356
imp 30357 92
imp 30358 132
imp 29779 30359
all 30360
= 29888 136
imp 30362 92
all 30363
imp 30364 92
imp 30365 502
= 137 2196
imp 30367 92
all 30368
imp 30369 92
= 2487 6278
imp 29932 2539
imp 30372 92
imp 30373 92
imp 30371 30374
imp 30375 92
imp 30376 92
all 30377
imp 30378 92
imp 30379 92
all 30380
imp 30381 92
imp 30382 92
all 30383
imp 30384 92
imp 30385 92
all 30386
imp 30387 92
imp 30370 30388
imp 30389 92
imp 30366 30390
imp 30391 92
imp 1900 3525
all 30393
all 30394
= 545 1907
imp 30396 92
all 30397
imp 30398 92
+ 1912 136
= 20 30400
imp 30401 92
all 30402
imp 30403 92
imp 30404 92
imp 30399 30405
imp 30406 92
imp 30407 92
imp 30395 30408
imp 30409 92
imp 30410 92
imp 823 30411
imp 30412 92
imp 30413 92
all 30414
imp 30415 92
imp 30416 92
all 30417
imp 30418 92
imp 30419 132
imp 30392 30420
all 30421
all 30422
spec 30423 20 5550
spec 30361 8 30424
spec 30331 136 30425
mp 29436 30426 5550
mp 30315 30427 5550
mp 2768 30301 30428
imp 29611 502
imp 29375 3135
imp 30431 92
imp 30432 92
imp 29617 30433
imp 30434 92
imp 30435 92
all 30436
imp 30437 92
imp 30438 92
all 30439
imp 30440 92
imp 30441 92
all 30442
imp 30443 92
imp 30444 92
all 30445
imp 30446 92
imp 29616 30447
imp 30448 92
imp 30430 30449
imp 30450 92
imp 30329 132
imp 30451 30452
imp 29783 502
imp 26033 2264
imp 30455 92
imp 30456 92
imp 29758 30457
imp 30458 92
imp 30459 92
imp 29789 30460
imp 30461 92
imp 30462 92
all 30463
imp 30464 92
imp 30465 92
all 30466
imp 30467 92
imp 30468 92
all 30469
imp 30470 92
imp 30471 92
all 30472
imp 30473 92
imp 29788 30474
imp 30475 92
imp 30454 30476
imp 30477 92
imp 30478 30359
all 30479
spec 30423 192 5550
spec 30480 0 30481
spec 30453 136 30482
mp 29338 30483 5550
mp 30315 30484 5550
mp 924 30429 30485
mp 30259 30271 30486
= 22510 30212
= 22515 0
imp 30489 30267
spec 134 22510 5550
spec 30490 30212 30491
= 0 30214
= 30214 0
* 136 21821
* 151 21821
= 30496 0
+ 12236 12236
+ 17316 17316
= 30499 0
+ 136 12236
+ 151 17316
= 30502 152
spec 56 136 5550
refl 30501
law 30505
subst 30503 12236 136 30504 30506
+ 0 17316
= 30499 30508
refl 30498
law 30510
subst 30509 12236 136 30504 30511
subst 30500 30501 22510 30507 30512
* 151 255
+ 17316 4568
= 30514 30515
* 733 11
+ 4534 4536
= 30517 30518
all 30519
spec 77 136 5550
spec 30520 54 30521
spec 30516 54 30522
subst 30497 30498 22510 30513 30523
= 30214 4568
refl 30212
law 30526
subst 30525 315 21821 21839 30527
subst 30494 30495 22510 30524 30528
subst 30493 30212 22510 30529 30527
mp 30488 30492 30530
mp 30255 30487 30531
mp 30218 30251 30532
subst 30211 30212 151 30213 30533
subst 9664 11 733 30206 30534
mp 29405 5550 30535
intro 30536
gen 30537
mp 29340 29401 30538
intro 30539
dne 30540
mp 3161 5550 30541
intro 30542
gen 30543
mp 29250 29311 30544
intro 30545
dne 30546
mp 156 5550 30547
intro 30548
gen 30549
mp 17694 17696 30550
intro 30551
dne 30552
mp 141 5550 30553
intro 30554
s 2363
+ 30556 0
= 30557 1
imp 30558 92
all 30559
imp 30560 92
imp 30561 2016
= 5 2363
imp 30563 92
all 30564
imp 30565 92
= 2018 20733
= 193 26327
imp 30568 92
all 30569
imp 30570 92
imp 30571 1618
all 30572
all 30573
* 29816 8
s 30575
= 1622 30576
imp 30577 92
all 30578
imp 30579 92
* 0 30576
+ 30581 733
= 20 30582
imp 30583 92
all 30584
imp 30585 92
imp 30586 92
imp 30580 30587
imp 30588 92
imp 30589 92
imp 30574 30590
imp 30591 92
imp 30592 92
imp 823 30593
imp 30594 92
imp 30595 92
all 30596
imp 30597 92
imp 30598 92
all 30599
imp 30600 92
imp 30601 2076
imp 30602 92
imp 30603 92
imp 30567 30604
imp 30605 92
imp 30606 92
all 30607
imp 30608 92
imp 30609 92
all 30610
imp 30611 92
imp 30612 92
all 30613
imp 30614 92
imp 30615 92
all 30616
imp 30617 92
imp 30566 30618
imp 30619 92
imp 30562 30620
imp 30621 92
imp 30561 630
imp 2067 3107
imp 30624 92
imp 30625 92
imp 30601 30626
imp 30627 92
imp 30628 92
imp 30567 30629
imp 30630 92
imp 30631 92
all 30632
imp 30633 92
imp 30634 92
all 30635
imp 30636 92
imp 30637 92
all 30638
imp 30639 92
imp 30640 92
all 30641
imp 30642 92
imp 30566 30643
imp 30644 92
imp 30623 30645
imp 30646 92
s 10903
+ 30648 0
= 30649 1
imp 30650 92
all 30651
imp 30652 92
imp 30653 4638
= 5 10903
imp 30655 92
all 30656
imp 30657 92
= 2018 2637
= 193 26484
imp 30660 92
all 30661
imp 30662 92
imp 30663 1618
all 30664
all 30665
* 29990 8
s 30667
= 1622 30668
imp 30669 92
all 30670
imp 30671 92
* 0 30668
+ 30673 733
= 20 30674
imp 30675 92
all 30676
imp 30677 92
imp 30678 92
imp 30672 30679
imp 30680 92
imp 30681 92
imp 30666 30682
imp 30683 92
imp 30684 92
imp 823 30685
imp 30686 92
imp 30687 92
all 30688
imp 30689 92
imp 30690 92
all 30691
imp 30692 92
imp 2067 6311
imp 30694 92
imp 30695 92
imp 30693 30696
imp 30697 92
imp 30698 92
imp 30659 30699
imp 30700 92
imp 30701 92
all 30702
imp 30703 92
imp 30704 92
all 30705
imp 30706 92
imp 30707 92
all 30708
imp 30709 92
imp 30710 92
all 30711
imp 30712 92
imp 30658 30713
imp 30714 92
imp 30654 30715
imp 30716 92
imp 30653 215
imp 30693 3024
imp 30719 92
imp 30720 92
imp 30659 30721
imp 30722 92
imp 30723 92
all 30724
imp 30725 92
imp 30726 92
all 30727
imp 30728 92
imp 30729 92
all 30730
imp 30731 92
imp 30732 92
all 30733
imp 30734 92
imp 30658 30735
imp 30736 92
imp 30718 30737
imp 30738 92
imp 30739 12426
imp 30717 30740
s 10960
+ 30742 0
= 30743 1
imp 30744 92
all 30745
imp 30746 92
imp 30747 502
= 5 10960
imp 30749 92
all 30750
imp 30751 92
= 2018 2307
= 193 26639
imp 30754 92
all 30755
imp 30756 92
imp 30757 1618
all 30758
all 30759
s 26327
* 30761 8
s 30762
= 1622 30763
imp 30764 92
all 30765
imp 30766 92
* 0 30763
+ 30768 733
= 20 30769
imp 30770 92
all 30771
imp 30772 92
imp 30773 92
imp 30767 30774
imp 30775 92
imp 30776 92
imp 30760 30777
imp 30778 92
imp 30779 92
imp 823 30780
imp 30781 92
imp 30782 92
all 30783
imp 30784 92
imp 30785 92
all 30786
imp 30787 92
imp 2067 2264
imp 30789 92
imp 30790 92
imp 30788 30791
imp 30792 92
imp 30793 92
imp 30753 30794
imp 30795 92
imp 30796 92
all 30797
imp 30798 92
imp 30799 92
all 30800
imp 30801 92
imp 30802 92
all 30803
imp 30804 92
imp 30805 92
all 30806
imp 30807 92
imp 30752 30808
imp 30809 92
imp 30748 30810
imp 30811 92
imp 30747 215
imp 30788 3024
imp 30814 92
imp 30815 92
imp 30753 30816
imp 30817 92
imp 30818 92
all 30819
imp 30820 92
imp 30821 92
all 30822
imp 30823 92
imp 30824 92
all 30825
imp 30826 92
imp 30827 92
all 30828
imp 30829 92
imp 30752 30830
imp 30831 92
imp 30813 30832
imp 30833 92
imp 30834 128
imp 30812 30835
all 30836
= 29438 136
imp 30838 92
all 30839
imp 30840 92
imp 30841 502
= 137 20733
imp 30843 92
all 30844
imp 30845 92
= 2487 2378
imp 29484 2539
imp 30848 92
imp 30849 92
imp 30847 30850
imp 30851 92
imp 30852 92
all 30853
imp 30854 92
imp 30855 92
all 30856
imp 30857 92
imp 30858 92
all 30859
imp 30860 92
imp 30861 92
all 30862
imp 30863 92
imp 30846 30864
imp 30865 92
imp 30842 30866
imp 30867 92
imp 30841 215
imp 29484 2564
imp 30870 92
imp 30871 92
imp 30847 30872
imp 30873 92
imp 30874 92
all 30875
imp 30876 92
imp 30877 92
all 30878
imp 30879 92
imp 30880 92
all 30881
imp 30882 92
imp 30883 92
all 30884
imp 30885 92
imp 30846 30886
imp 30887 92
imp 30869 30888
imp 30889 92
imp 30890 128
imp 30868 30891
all 30892
all 30893
spec 2590 1318 5550
spec 30894 1 30895
spec 30837 20 30896
spec 30741 54 30897
= 30649 8
imp 30899 92
all 30900
imp 30901 92
imp 30902 4638
= 11 10903
imp 30904 92
all 30905
imp 30906 92
= 1596 2637
imp 1685 6311
imp 30909 92
imp 30910 92
imp 30693 30911
imp 30912 92
imp 30913 92
imp 30908 30914
imp 30915 92
imp 30916 92
all 30917
imp 30918 92
imp 30919 92
all 30920
imp 30921 92
imp 30922 92
all 30923
imp 30924 92
imp 30925 92
all 30926
imp 30927 92
imp 30907 30928
imp 30929 92
imp 30903 30930
imp 30931 92
subst 30932 136 1 5550 5550
mp 30647 30898 30933
spec 2097 1318 5550
mp 30622 30934 30935
subst 668 20 54 30936 10336
= 448 20572
imp 30938 92
all 30939
imp 30940 92
+ 20577 151
= 20 30942
imp 30943 92
all 30944
imp 30945 92
imp 30946 92
imp 30941 30947
imp 30948 92
imp 30949 92
imp 29161 30950
imp 30951 92
imp 30952 92
imp 823 30953
imp 30954 92
imp 30955 92
all 30956
imp 30957 92
imp 30958 92
all 30959
imp 30960 92
imp 20752 3525
all 30962
all 30963
imp 30964 23436
imp 30965 92
imp 30966 92
imp 823 30967
imp 30968 92
imp 30969 92
all 30970
imp 30971 92
imp 30972 92
all 30973
imp 30974 92
imp 30975 511
imp 27649 511
all 30977
spec 3477 315 5550
mp 711 30979 9041
spec 30978 447 30980
spec 30976 8 30981
mp 30961 30982 5550
subst 887 54 20 30937 30983
mp 141 5550 30984
intro 30985
mp 17612 30555 30986
intro 30987
dne 30988
intro 30989
mp 29153 5550 5550
intro 30991
intro 30992
mp 29155 5550 30993
intro 30994
dne 30995
mp 29153 30990 30996
intro 30997
mp 28647 5550 5550
intro 30999
intro 31000
mp 29155 5550 31001
intro 31002
dne 31003
mp 28647 30998 31004
intro 31005
mp 29156 31006 5550
mp 141 5550 31007
intro 31008
gen 31009
mp 29158 29217 31010
intro 31011
dne 31012
intro 31013
intro 31014
gen 31015
gen 31016
gen 31017
intro 31018
gen 31019
mp 28925 29152 31020
mp 3545 28835 31021
intro 31022
imp 1424 511
all 31024
imp 3475 31025
all 31026
imp 1397 511
all 31028
ind 3475
spec 110 54 5550
subst 511 54 0 27939 31031
intro 31032
gen 31033
mp 31029 31030 31034
subst 580 8 1475 28574 11713
spec 870 0 5550
spec 869 136 31037
imp 27977 511
spec 31039 0 5550
mp 1474 31040 28582
mp 511 31038 31041
mp 920 31042 5550
subst 511 1475 8 31036 31043
mp 456 5550 31044
intro 31045
gen 31046
mp 1481 28041 31047
intro 31048
dne 31049
intro 31050
gen 31051
intro 31052
gen 31053
mp 31027 31035 31054
intro 31055
gen 31056
mp 3478 31023 31057
intro 31058
= 23515 734
imp 31060 92
all 31061
imp 31062 92
imp 31063 4638
= 1622 1307
imp 31065 92
all 31066
imp 31067 92
= 25970 1828
imp 26033 6311
imp 31070 92
imp 31071 92
imp 28683 31072
imp 31073 92
imp 31074 92
imp 31069 31075
imp 31076 92
imp 31077 92
all 31078
imp 31079 92
imp 31080 92
all 31081
imp 31082 92
imp 31083 92
all 31084
imp 31085 92
imp 31086 92
all 31087
imp 31088 92
imp 31068 31089
imp 31090 92
imp 31064 31091
imp 31092 92
imp 31063 215
imp 28683 26036
imp 31095 92
imp 31096 92
imp 31069 31097
imp 31098 92
imp 31099 92
all 31100
imp 31101 92
imp 31102 92
all 31103
imp 31104 92
imp 31105 92
all 31106
imp 31107 92
imp 31108 92
all 31109
imp 31110 92
imp 31068 31111
imp 31112 92
imp 31094 31113
imp 31114 92
imp 31115 12426
imp 31093 31116
= 28722 1307
imp 31118 92
all 31119
imp 31120 92
imp 31121 502
= 26133 2231
imp 28756 26837
imp 31124 92
imp 31125 92
imp 31123 31126
imp 31127 92
imp 31128 92
all 31129
imp 31130 92
imp 31131 92
all 31132
imp 31133 92
imp 31134 92
all 31135
imp 31136 92
imp 31137 92
all 31138
imp 31139 92
imp 14477 31140
imp 31141 92
imp 31122 31142
imp 31143 92
imp 31121 215
imp 28756 26204
imp 31146 92
imp 31147 92
imp 31123 31148
imp 31149 92
imp 31150 92
all 31151
imp 31152 92
imp 31153 92
all 31154
imp 31155 92
imp 31156 92
all 31157
imp 31158 92
imp 31159 92
all 31160
imp 31161 92
imp 14477 31162
imp 31163 92
imp 31145 31164
imp 31165 92
imp 31166 128
imp 31144 31167
all 31168
imp 29409 215
imp 29285 2564
imp 31171 92
imp 31172 92
imp 29415 31173
imp 31174 92
imp 31175 92
all 31176
imp 31177 92
imp 31178 92
all 31179
imp 31180 92
imp 31181 92
all 31182
imp 31183 92
imp 31184 92
all 31185
imp 31186 92
imp 29414 31187
imp 31188 92
imp 31170 31189
imp 31190 92
imp 31191 128
imp 29436 31192
all 31193
all 31194
spec 2590 447 5550
spec 31195 261 31196
spec 31169 20 31197
spec 31117 11 31198
mp 3464 31199 5550
imp 2914 630
imp 2970 3107
imp 31202 92
imp 31203 92
imp 2946 31204
imp 31205 92
imp 31206 92
imp 2922 31207
imp 31208 92
imp 31209 92
all 31210
imp 31211 92
imp 31212 92
all 31213
imp 31214 92
imp 31215 92
all 31216
imp 31217 92
imp 31218 92
all 31219
imp 31220 92
imp 2920 31221
imp 31222 92
imp 31201 31223
imp 31224 92
= 2910 734
imp 31226 92
all 31227
imp 31228 92
imp 31229 215
= 25970 1241
imp 2946 26036
imp 31232 92
imp 31233 92
imp 31231 31234
imp 31235 92
imp 31236 92
all 31237
imp 31238 92
imp 31239 92
all 31240
imp 31241 92
imp 31242 92
all 31243
imp 31244 92
imp 31245 92
all 31246
imp 31247 92
imp 14722 31248
imp 31249 92
imp 31230 31250
imp 31251 92
imp 31063 9397
* 62 1558
= 31254 20
imp 31255 92
imp 1719 31256
imp 31257 92
imp 31258 92
imp 26033 31259
imp 31260 92
imp 31261 92
imp 28683 31262
imp 31263 92
imp 31264 92
imp 31069 31265
imp 31266 92
imp 31267 92
all 31268
imp 31269 92
imp 31270 92
all 31271
imp 31272 92
imp 31273 92
all 31274
imp 31275 92
imp 31276 92
all 31277
imp 31278 92
imp 31068 31279
imp 31280 92
imp 31253 31281
imp 31282 92
imp 31252 31283
imp 31225 31284
imp 1886 502
imp 1932 27184
imp 31287 92
imp 31288 92
imp 1895 31289
imp 31290 92
imp 31291 92
all 31292
imp 31293 92
imp 31294 92
all 31295
imp 31296 92
imp 31297 92
all 31298
imp 31299 92
imp 31300 92
all 31301
imp 31302 92
imp 1893 31303
imp 31304 92
imp 31286 31305
imp 31306 92
= 1882 1307
imp 31308 92
all 31309
imp 31310 92
imp 31311 215
= 26133 1598
imp 1932 26204
imp 31314 92
imp 31315 92
imp 31313 31316
imp 31317 92
imp 31318 92
all 31319
imp 31320 92
imp 31321 92
all 31322
imp 31323 92
imp 31324 92
all 31325
imp 31326 92
imp 31327 92
all 31328
imp 31329 92
imp 14772 31330
imp 31331 92
imp 31312 31332
imp 31333 92
imp 31121 240
imp 26201 2412
imp 31336 92
imp 31337 92
imp 28756 31338
imp 31339 92
imp 31340 92
imp 31123 31341
imp 31342 92
imp 31343 92
all 31344
imp 31345 92
imp 31346 92
all 31347
imp 31348 92
imp 31349 92
all 31350
imp 31351 92
imp 31352 92
all 31353
imp 31354 92
imp 14477 31355
imp 31356 92
imp 31335 31357
imp 31358 92
imp 31334 31359
imp 31307 31360
all 31361
= 7717 136
imp 31363 92
all 31364
imp 31365 92
imp 31366 502
= 137 1208
imp 31368 92
all 31369
imp 31370 92
= 2487 1820
imp 13565 2539
imp 31373 92
imp 31374 92
imp 31372 31375
imp 31376 92
imp 31377 92
all 31378
imp 31379 92
imp 31380 92
all 31381
imp 31382 92
imp 31383 92
all 31384
imp 31385 92
imp 31386 92
all 31387
imp 31388 92
imp 31371 31389
imp 31390 92
imp 31367 31391
imp 31392 92
= 7717 261
imp 31394 92
all 31395
imp 31396 92
imp 31397 215
= 2628 1820
imp 13565 2667
imp 31400 92
imp 31401 92
imp 31399 31402
imp 31403 92
imp 31404 92
all 31405
imp 31406 92
imp 31407 92
all 31408
imp 31409 92
imp 31410 92
all 31411
imp 31412 92
imp 31413 92
all 31414
imp 31415 92
imp 4301 31416
imp 31417 92
imp 31398 31418
imp 31419 92
imp 29315 240
imp 29285 2726
imp 31422 92
imp 31423 92
imp 29317 31424
imp 31425 92
imp 31426 92
all 31427
imp 31428 92
imp 31429 92
all 31430
imp 31431 92
imp 31432 92
all 31433
imp 31434 92
imp 31435 92
all 31436
imp 31437 92
imp 4377 31438
imp 31439 92
imp 31421 31440
imp 31441 92
imp 31420 31442
imp 31393 31443
all 31444
all 31445
spec 2752 151 5550
spec 31446 136 31447
spec 31362 8 31448
spec 31285 0 31449
mp 2288 31450 5550
mp 2362 31451 5550
mp 2436 31200 31452
intro 31453
intro 31454
intro 31455
gen 31456
gen 31457
gen 31458
gen 31459
gen 31460
mp 3473 31059 31461
intro 31462
imp 16470 3409
all 31464
all 31465
= 316 16475
imp 31467 92
all 31468
imp 31469 92
+ 16480 54
= 20 31471
imp 31472 92
all 31473
imp 31474 92
imp 31475 92
imp 31470 31476
imp 31477 92
imp 31478 92
imp 31466 31479
imp 31480 92
imp 31481 92
imp 823 31482
imp 31483 92
imp 31484 92
all 31485
imp 31486 92
imp 31487 92
all 31488
imp 31489 92
imp 3438 31490
all 31491
imp 827 3409
all 31493
all 31494
imp 31495 851
imp 31496 92
imp 31497 92
imp 823 31498
imp 31499 92
imp 31500 92
all 31501
imp 31502 92
imp 31503 92
all 31504
imp 31505 92
ind 3438
spec 862 54 5550
mp 31506 31507 31508
imp 1311 3409
all 31510
all 31511
imp 31512 1413
imp 31513 92
imp 31514 92
imp 823 31515
imp 31516 92
imp 31517 92
all 31518
imp 31519 92
imp 31520 92
all 31521
imp 31522 92
imp 1201 3409
all 31524
all 31525
imp 31526 1295
imp 31527 92
imp 31528 92
imp 823 31529
imp 31530 92
imp 31531 92
all 31532
imp 31533 92
imp 31534 92
all 31535
imp 31536 92
s 12236
+ 31538 0
= 31539 1320
imp 31540 92
all 31541
imp 31542 92
+ 1325 12236
= 20 31544
imp 31545 92
all 31546
imp 31547 92
imp 31548 92
imp 31543 31549
imp 31550 92
imp 31551 92
imp 31512 31552
imp 31553 92
imp 31554 92
imp 823 31555
imp 31556 92
imp 31557 92
all 31558
imp 31559 92
imp 31560 92
all 31561
imp 31562 92
imp 31537 31563
all 31564
spec 1348 54 5550
spec 31565 0 31566
spec 31564 54 31567
mp 3438 31568 5550
subst 31523 340 54 21841 31569
intro 31570
gen 31571
mp 31492 31509 31572
mp 3439 31463 31573
intro 31574
imp 3315 92
all 31576
= 7717 151
imp 31578 92
all 31579
imp 31580 92
imp 31581 215
= 152 1208
imp 31583 92
all 31584
imp 31585 92
= 2187 1820
imp 13565 2824
imp 31588 92
imp 31589 92
imp 31587 31590
imp 31591 92
imp 31592 92
all 31593
imp 31594 92
imp 31595 92
all 31596
imp 31597 92
imp 31598 92
all 31599
imp 31600 92
imp 31601 92
all 31602
imp 31603 92
imp 31586 31604
imp 31605 92
imp 31582 31606
imp 31607 92
imp 31608 2847
imp 31609 92
imp 31610 92
imp 2820 31611
imp 31612 92
imp 31613 92
all 31614
imp 31615 92
imp 31616 92
all 31617
imp 31618 92
imp 31619 92
all 31620
imp 31621 92
spec 2862 136 5550
spec 31622 20 31623
spec 9752 0 9753
spec 5548 8 31625
imp 2914 4638
imp 2970 6311
imp 31628 92
imp 31629 92
imp 2946 31630
imp 31631 92
imp 31632 92
imp 2922 31633
imp 31634 92
imp 31635 92
all 31636
imp 31637 92
imp 31638 92
all 31639
imp 31640 92
imp 31641 92
all 31642
imp 31643 92
imp 31644 92
all 31645
imp 31646 92
imp 2920 31647
imp 31648 92
imp 31627 31649
imp 31650 92
imp 13538 215
imp 13565 13107
imp 31653 92
imp 31654 92
imp 13541 31655
imp 31656 92
imp 31657 92
all 31658
imp 31659 92
imp 31660 92
all 31661
imp 31662 92
imp 31663 92
all 31664
imp 31665 92
imp 31666 92
all 31667
imp 31668 92
imp 6379 31669
imp 31670 92
imp 31652 31671
imp 31672 92
imp 31673 2847
imp 31674 92
imp 31675 92
imp 2536 31676
imp 31677 92
imp 31678 92
all 31679
imp 31680 92
imp 31681 92
all 31682
imp 31683 92
imp 31684 1154
imp 31651 31685
imp 13631 215
imp 13658 13158
imp 31688 92
imp 31689 92
imp 13634 31690
imp 31691 92
imp 31692 92
all 31693
imp 31694 92
imp 31695 92
all 31696
imp 31697 92
imp 31698 92
all 31699
imp 31700 92
imp 31701 92
all 31702
imp 31703 92
imp 6383 31704
imp 31705 92
imp 31687 31706
imp 31707 92
imp 31708 2847
imp 31709 92
imp 31710 92
imp 2258 31711
imp 31712 92
imp 31713 92
all 31714
imp 31715 92
imp 31716 92
all 31717
imp 31718 92
imp 31719 132
imp 31307 31720
all 31721
= 7940 733
imp 31723 92
all 31724
imp 31725 92
imp 31726 215
= 2916 1598
imp 31728 92
all 31729
imp 31730 92
= 2921 1904
imp 13776 2973
imp 31733 92
imp 31734 92
imp 31732 31735
imp 31736 92
imp 31737 92
all 31738
imp 31739 92
imp 31740 92
all 31741
imp 31742 92
imp 31743 92
all 31744
imp 31745 92
imp 31746 92
all 31747
imp 31748 92
imp 31731 31749
imp 31750 92
imp 31727 31751
imp 31752 92
imp 31753 2847
imp 31754 92
imp 31755 92
imp 1685 31756
imp 31757 92
imp 31758 92
all 31759
imp 31760 92
imp 31761 92
all 31762
imp 31763 92
imp 31764 132
imp 31393 31765
all 31766
all 31767
spec 3010 151 5550
spec 31768 136 31769
spec 31722 20 31770
spec 31686 0 31771
mp 3131 31772 5550
mp 3315 31773 5550
mp 145 31626 31774
imp 27966 2809
imp 31776 92
imp 31777 92
imp 823 31778
imp 31779 92
imp 31780 92
all 31781
imp 31782 92
imp 31783 92
all 31784
imp 31785 92
imp 31673 3371
imp 31787 92
imp 31788 92
imp 2536 31789
imp 31790 92
imp 31791 92
all 31792
imp 31793 92
imp 31794 92
all 31795
imp 31796 92
imp 28216 5632
imp 31798 92
imp 31799 92
imp 823 31800
imp 31801 92
imp 31802 92
all 31803
imp 31804 92
imp 31805 92
all 31806
imp 31807 92
imp 31808 132
imp 31797 31809
imp 31708 3371
imp 31811 92
imp 31812 92
imp 2258 31813
imp 31814 92
imp 31815 92
all 31816
imp 31817 92
imp 31818 92
all 31819
imp 31820 92
imp 28254 132
imp 31821 31822
all 31823
imp 31753 3371
imp 31825 92
imp 31826 92
imp 1685 31827
imp 31828 92
imp 31829 92
all 31830
imp 31831 92
imp 31832 92
all 31833
imp 31834 92
imp 1428 28308
all 31836
all 31837
imp 31838 1463
imp 31839 92
imp 31840 92
imp 823 31841
imp 31842 92
imp 31843 92
all 31844
imp 31845 92
imp 31846 92
all 31847
imp 31848 92
imp 31849 132
imp 31835 31850
all 31851
all 31852
spec 3387 151 5550
spec 31853 136 31854
spec 31824 0 31855
spec 31810 8 31856
mp 3315 31857 5550
mp 31786 31858 5550
mp 228 31775 31859
mp 141 5550 31860
intro 31861
gen 31862
mp 31577 31624 31863
intro 31864
dne 31865
intro 31866
intro 31867
gen 31868
gen 31869
gen 31870
gen 31871
mp 3393 31575 31872
intro 31873
imp 20720 1618
all 31875
all 31876
imp 31877 30950
imp 31878 92
imp 31879 92
imp 823 31880
imp 31881 92
imp 31882 92
all 31883
imp 31884 92
imp 31885 92
all 31886
imp 31887 92
imp 31252 3371
imp 31889 92
imp 31890 92
imp 31888 31891
imp 31892 92
imp 31893 92
all 31894
imp 31895 92
imp 31896 92
all 31897
imp 31898 92
imp 3361 132
imp 31899 31900
all 31901
all 31902
imp 3386 31903
all 31904
= 1622 1
imp 31906 92
all 31907
imp 31908 92
imp 31909 215
= 2018 1208
imp 2223 3024
imp 31912 92
imp 31913 92
imp 31911 31914
imp 31915 92
imp 31916 92
all 31917
imp 31918 92
imp 31919 92
all 31920
imp 31921 92
imp 31922 92
all 31923
imp 31924 92
imp 31925 92
all 31926
imp 31927 92
imp 13477 31928
imp 31929 92
imp 31910 31930
imp 31931 92
imp 31932 3371
imp 31933 92
imp 31934 92
imp 2067 31935
imp 31936 92
imp 31937 92
all 31938
imp 31939 92
imp 31940 92
all 31941
imp 31942 92
imp 27934 132
imp 31943 31944
all 31945
all 31946
ind 3386
imp 775 145
spec 134 8 5550
spec 31949 0 31950
imp 827 1444
all 31952
all 31953
imp 31954 1386
imp 31955 92
imp 31956 92
imp 823 31957
imp 31958 92
imp 31959 92
all 31960
imp 31961 92
imp 31962 92
all 31963
imp 31964 92
imp 31965 325
spec 1399 20 5550
spec 31966 0 31967
mp 27934 31968 5550
subst 425 0 54 31969 10059
= 2910 1
imp 31971 92
all 31972
imp 31973 92
imp 31974 215
= 5 1056
imp 31976 92
all 31977
imp 31978 92
= 2018 1241
imp 2946 3024
imp 31981 92
imp 31982 92
imp 31980 31983
imp 31984 92
imp 31985 92
all 31986
imp 31987 92
imp 31988 92
all 31989
imp 31990 92
imp 31991 92
all 31992
imp 31993 92
imp 31994 92
all 31995
imp 31996 92
imp 31979 31997
imp 31998 92
imp 31975 31999
imp 32000 92
imp 32001 2847
imp 32002 92
imp 32003 92
imp 2067 32004
imp 32005 92
imp 32006 92
all 32007
imp 32008 92
imp 32009 92
all 32010
imp 32011 92
imp 32012 325
spec 3058 20 5550
spec 32013 8 32014
mp 31943 32015 5550
subst 775 54 0 31970 32016
mp 128 31951 32017
intro 32018
intro 32019
gen 32020
gen 32021
mp 31947 31948 32022
imp 27977 92
all 32024
imp 1201 28014
all 32026
all 32027
imp 32028 1295
imp 32029 92
imp 32030 92
imp 823 32031
imp 32032 92
imp 32033 92
all 32034
imp 32035 92
imp 32036 92
all 32037
imp 32038 92
imp 32039 92
all 32040
imp 32041 92
spec 1353 136 5550
spec 32042 20 32043
imp 31684 92
all 32045
= 7840 151
imp 32047 92
all 32048
imp 32049 92
imp 32050 215
= 152 1241
imp 32052 92
all 32053
imp 32054 92
= 2187 1941
imp 13658 2824
imp 32057 92
imp 32058 92
imp 32056 32059
imp 32060 92
imp 32061 92
all 32062
imp 32063 92
imp 32064 92
all 32065
imp 32066 92
imp 32067 92
all 32068
imp 32069 92
imp 32070 92
all 32071
imp 32072 92
imp 32055 32073
imp 32074 92
imp 32051 32075
imp 32076 92
imp 32077 2847
imp 32078 92
imp 32079 92
imp 2820 32080
imp 32081 92
imp 32082 92
all 32083
imp 32084 92
imp 32085 92
all 32086
imp 32087 92
imp 32088 92
all 32089
imp 32090 92
spec 2862 151 5550
spec 32091 136 32092
imp 1893 2917
= 6375 1056
imp 32095 92
all 32096
imp 32097 92
imp 32098 215
imp 32099 92
imp 32094 32100
imp 32101 92
imp 32102 92
all 32103
= 28 1208
imp 32105 92
all 32106
imp 32107 92
imp 32108 5055
imp 13408 215
imp 32110 92
imp 32109 32111
imp 32112 92
imp 32113 92
all 32114
imp 32115 92
spec 3068 733 5550
spec 32116 151 32117
+ 12792 0
= 32119 151
imp 32120 92
all 32121
imp 32122 92
= 2916 12792
imp 32124 92
all 32125
imp 32126 92
= 1889 4726
imp 32128 92
all 32129
imp 32130 92
+ 4726 0
= 32132 8
imp 32133 92
all 32134
imp 32135 92
imp 32136 10458
imp 32131 32137
spec 10471 67 10472
spec 32138 136 32139
= 151 67
imp 22424 10458
spec 134 151 5550
spec 32142 67 32143
= 448 3569
imp 32145 92
all 32146
imp 32147 92
+ 3574 151
= 20 32149
imp 32150 92
all 32151
imp 32152 92
imp 32153 92
imp 32148 32154
imp 32155 92
imp 32156 92
imp 3566 32157
imp 32158 92
imp 32159 92
imp 823 32160
imp 32161 92
imp 32162 92
all 32163
imp 32164 92
imp 32165 92
all 32166
imp 32167 92
= 7840 3184
imp 32169 92
all 32170
imp 32171 92
imp 32172 215
+ 3184 0
= 32174 1241
imp 32175 92
all 32176
imp 32177 92
+ 10720 136
= 32179 1941
+ 6234 54
= 193 32181
imp 32182 92
all 32183
imp 32184 92
imp 32185 1618
all 32186
all 32187
s 3227
* 32189 8
s 32190
= 448 32191
imp 32192 92
all 32193
imp 32194 92
* 0 32191
+ 32196 151
= 20 32197
imp 32198 92
all 32199
imp 32200 92
imp 32201 92
imp 32195 32202
imp 32203 92
imp 32204 92
imp 32188 32205
imp 32206 92
imp 32207 92
imp 823 32208
imp 32209 92
imp 32210 92
all 32211
imp 32212 92
imp 32213 92
all 32214
imp 32215 92
imp 32216 2338
imp 32217 92
imp 32218 92
imp 13658 32219
imp 32220 92
imp 32221 92
imp 32180 32222
imp 32223 92
imp 32224 92
all 32225
imp 32226 92
imp 32227 92
all 32228
imp 32229 92
imp 32230 92
all 32231
imp 32232 92
imp 32233 92
all 32234
imp 32235 92
imp 32178 32236
imp 32237 92
imp 32173 32238
imp 32239 92
= 1056 62
imp 32241 92
imp 32240 32242
imp 32243 92
imp 32244 92
imp 32168 32245
imp 32246 92
imp 32247 92
all 32248
imp 32249 92
imp 32250 92
all 32251
imp 32252 92
+ 1904 54
= 193 32254
imp 32255 92
all 32256
imp 32257 92
imp 32258 1618
all 32259
all 32260
s 10720
* 32262 8
s 32263
= 448 32264
imp 32265 92
all 32266
imp 32267 92
* 0 32264
+ 32269 151
= 20 32270
imp 32271 92
all 32272
imp 32273 92
imp 32274 92
imp 32268 32275
imp 32276 92
imp 32277 92
imp 32261 32278
imp 32279 92
imp 32280 92
imp 823 32281
imp 32282 92
imp 32283 92
all 32284
imp 32285 92
imp 32286 92
all 32287
imp 32288 92
= 7940 3224
imp 32290 92
all 32291
imp 32292 92
imp 32293 215
+ 3224 0
= 32295 1598
imp 32296 92
all 32297
imp 32298 92
+ 3235 136
= 32300 1904
+ 6432 54
= 193 32302
imp 32303 92
all 32304
imp 32305 92
imp 32306 1618
all 32307
all 32308
+ 1896 54
s 32310
* 32311 8
s 32312
= 448 32313
imp 32314 92
all 32315
imp 32316 92
* 0 32313
+ 32318 151
= 20 32319
imp 32320 92
all 32321
imp 32322 92
imp 32323 92
imp 32317 32324
imp 32325 92
imp 32326 92
imp 32309 32327
imp 32328 92
imp 32329 92
imp 823 32330
imp 32331 92
imp 32332 92
all 32333
imp 32334 92
imp 32335 92
all 32336
imp 32337 92
imp 32338 2338
imp 32339 92
imp 32340 92
imp 13776 32341
imp 32342 92
imp 32343 92
imp 32301 32344
imp 32345 92
imp 32346 92
all 32347
imp 32348 92
imp 32349 92
all 32350
imp 32351 92
imp 32352 92
all 32353
imp 32354 92
imp 32355 92
all 32356
imp 32357 92
imp 32299 32358
imp 32359 92
imp 32294 32360
imp 32361 92
= 1063 62
imp 32363 92
imp 32362 32364
imp 32365 92
imp 32366 92
imp 32289 32367
imp 32368 92
imp 32369 92
all 32370
imp 32371 92
imp 32372 92
all 32373
imp 32374 92
= 10734 1063
imp 6379 32376
= 6228 1063
imp 32378 92
all 32379
imp 32380 92
imp 32381 502
imp 32382 92
imp 32377 32383
imp 32384 92
imp 13749 215
imp 13776 6507
imp 32387 92
imp 32388 92
imp 13752 32389
imp 32390 92
imp 32391 92
all 32392
imp 32393 92
imp 32394 92
all 32395
imp 32396 92
imp 32397 92
all 32398
imp 32399 92
imp 32400 92
all 32401
imp 32402 92
imp 6549 32403
imp 32404 92
imp 32386 32405
imp 32406 92
imp 32407 2847
imp 32408 92
imp 32409 92
imp 2970 32410
imp 32411 92
imp 32412 92
all 32413
imp 32414 92
imp 32415 92
all 32416
imp 32417 92
= 733 62
imp 32418 32419
imp 32385 32420
imp 32375 32421
= 13839 3176
imp 32423 92
all 32424
imp 32425 92
imp 32426 215
+ 3176 0
= 32428 1820
imp 32429 92
all 32430
imp 32431 92
+ 32254 136
= 32433 1933
+ 6598 54
= 193 32435
imp 32436 92
all 32437
imp 32438 92
imp 32439 1618
all 32440
all 32441
s 32181
* 32443 8
s 32444
= 448 32445
imp 32446 92
all 32447
imp 32448 92
* 0 32445
+ 32450 151
= 20 32451
imp 32452 92
all 32453
imp 32454 92
imp 32455 92
imp 32449 32456
imp 32457 92
imp 32458 92
imp 32442 32459
imp 32460 92
imp 32461 92
imp 823 32462
imp 32463 92
imp 32464 92
all 32465
imp 32466 92
imp 32467 92
all 32468
imp 32469 92
imp 32470 2338
imp 32471 92
imp 32472 92
imp 13870 32473
imp 32474 92
imp 32475 92
imp 32434 32476
imp 32477 92
imp 32478 92
all 32479
imp 32480 92
imp 32481 92
all 32482
imp 32483 92
imp 32484 92
all 32485
imp 32486 92
imp 32487 92
all 32488
imp 32489 92
imp 32432 32490
imp 32491 92
imp 32427 32492
imp 32493 92
= 1208 62
imp 32495 92
imp 32494 32496
imp 32497 92
imp 32498 92
imp 3263 32499
imp 32500 92
imp 32501 92
all 32502
imp 32503 92
imp 32504 92
all 32505
imp 32506 92
= 13420 1208
imp 6383 32508
imp 15073 502
imp 32510 92
imp 32509 32511
imp 32512 92
imp 13843 215
imp 13870 6672
imp 32515 92
imp 32516 92
imp 13846 32517
imp 32518 92
imp 32519 92
all 32520
imp 32521 92
imp 32522 92
all 32523
imp 32524 92
imp 32525 92
all 32526
imp 32527 92
imp 32528 92
all 32529
imp 32530 92
imp 6715 32531
imp 32532 92
imp 32514 32533
imp 32534 92
imp 32535 2847
imp 32536 92
imp 32537 92
imp 1969 32538
imp 32539 92
imp 32540 92
all 32541
imp 32542 92
imp 32543 92
all 32544
imp 32545 92
imp 32546 32241
imp 32513 32547
imp 32507 32548
all 32549
= 193 32310
imp 32551 92
all 32552
imp 32553 92
imp 32554 1618
all 32555
all 32556
s 32254
* 32558 8
s 32559
= 448 32560
imp 32561 92
all 32562
imp 32563 92
* 0 32560
+ 32565 151
= 20 32566
imp 32567 92
all 32568
imp 32569 92
imp 32570 92
imp 32564 32571
imp 32572 92
imp 32573 92
imp 32557 32574
imp 32575 92
imp 32576 92
imp 823 32577
imp 32578 92
imp 32579 92
all 32580
imp 32581 92
imp 32582 92
all 32583
imp 32584 92
= 13909 10720
imp 32586 92
all 32587
imp 32588 92
imp 32589 215
+ 10720 0
= 32591 1941
imp 32592 92
all 32593
imp 32594 92
+ 3227 136
= 32596 1896
+ 6759 54
= 193 32598
imp 32599 92
all 32600
imp 32601 92
imp 32602 1618
all 32603
all 32604
s 32302
* 32606 8
s 32607
= 448 32608
imp 32609 92
all 32610
imp 32611 92
* 0 32608
+ 32613 151
= 20 32614
imp 32615 92
all 32616
imp 32617 92
imp 32618 92
imp 32612 32619
imp 32620 92
imp 32621 92
imp 32605 32622
imp 32623 92
imp 32624 92
imp 823 32625
imp 32626 92
imp 32627 92
all 32628
imp 32629 92
imp 32630 92
all 32631
imp 32632 92
imp 32633 2338
imp 32634 92
imp 32635 92
imp 13939 32636
imp 32637 92
imp 32638 92
imp 32597 32639
imp 32640 92
imp 32641 92
all 32642
imp 32643 92
imp 32644 92
all 32645
imp 32646 92
imp 32647 92
all 32648
imp 32649 92
imp 32650 92
all 32651
imp 32652 92
imp 32595 32653
imp 32654 92
imp 32590 32655
imp 32656 92
imp 32657 2890
imp 32658 92
imp 32659 92
imp 32585 32660
imp 32661 92
imp 32662 92
all 32663
imp 32664 92
imp 32665 92
all 32666
imp 32667 92
= 14198 1241
imp 6549 32669
imp 15126 502
imp 32671 92
imp 32670 32672
imp 32673 92
imp 13913 215
imp 13939 6833
imp 32676 92
imp 32677 92
imp 13915 32678
imp 32679 92
imp 32680 92
all 32681
imp 32682 92
imp 32683 92
all 32684
imp 32685 92
imp 32686 92
all 32687
imp 32688 92
imp 32689 92
all 32690
imp 32691 92
imp 6872 32692
imp 32693 92
imp 32675 32694
imp 32695 92
imp 32696 2847
imp 32697 92
imp 32698 92
imp 13104 32699
imp 32700 92
imp 32701 92
all 32702
imp 32703 92
imp 32704 92
all 32705
imp 32706 92
imp 32707 2846
imp 32674 32708
imp 32668 32709
all 32710
all 32711
= 13972 3213
imp 32713 92
all 32714
imp 32715 92
imp 32716 215
= 3219 1904
imp 32718 92
all 32719
imp 32720 92
= 3225 6234
imp 14006 3266
imp 32723 92
imp 32724 92
imp 32722 32725
imp 32726 92
imp 32727 92
all 32728
imp 32729 92
imp 32730 92
all 32731
imp 32732 92
imp 32733 92
all 32734
imp 32735 92
imp 32736 92
all 32737
imp 32738 92
imp 32721 32739
imp 32740 92
imp 32717 32741
imp 32742 92
imp 32743 2890
imp 32744 92
imp 32745 92
imp 3212 32746
imp 32747 92
imp 32748 92
all 32749
imp 32750 92
imp 32751 92
all 32752
imp 32753 92
= 152 1820
imp 32755 92
all 32756
imp 32757 92
= 159 1598
imp 32758 32759
= 6752 151
imp 32761 92
all 32762
imp 32763 92
imp 32764 502
imp 32765 92
imp 32760 32766
imp 32767 92
imp 13976 215
imp 14006 2867
imp 32770 92
imp 32771 92
imp 13982 32772
imp 32773 92
imp 32774 92
all 32775
imp 32776 92
imp 32777 92
all 32778
imp 32779 92
imp 32780 92
all 32781
imp 32782 92
imp 32783 92
all 32784
imp 32785 92
imp 13981 32786
imp 32787 92
imp 32769 32788
imp 32789 92
imp 32790 2847
imp 32791 92
imp 32792 92
imp 1879 32793
imp 32794 92
imp 32795 92
all 32796
imp 32797 92
imp 32798 92
all 32799
imp 32800 92
imp 32801 2846
imp 32768 32802
imp 32754 32803
all 32804
all 32805
all 32806
spec 3322 1056 5550
spec 32807 733 32808
spec 32712 151 32809
spec 32550 0 32810
spec 32422 8 32811
= 7940 136
imp 32813 92
all 32814
imp 32815 92
imp 32816 215
= 2487 1904
imp 13776 2564
imp 32819 92
imp 32820 92
imp 32818 32821
imp 32822 92
imp 32823 92
all 32824
imp 32825 92
imp 32826 92
all 32827
imp 32828 92
imp 32829 92
all 32830
imp 32831 92
imp 32832 92
all 32833
imp 32834 92
imp 21257 32835
imp 32836 92
imp 32817 32837
imp 32838 92
imp 32839 32364
imp 32840 92
imp 32841 92
imp 2158 32842
imp 32843 92
imp 32844 92
all 32845
imp 32846 92
imp 32847 92
all 32848
imp 32849 92
= 1307 0
= 0 3213
spec 19334 54 19335
refl 11156
law 32854
subst 32852 11156 11130 32853 32855
= 3213 0
+ 1056 1
s 32858
= 32859 217
add0 733
law 32861
refl 11162
law 32863
subst 32860 11161 733 32862 32864
addS 733 1
law 32866
subst 32857 11162 734 32865 32867
subst 32852 11156 734 32868 32855
subst 32851 11156 11130 32853 32869
subst 32851 11130 11156 32856 32870
subst 32850 734 11156 32871 5550
mp 32253 32812 32872
mp 32102 32873 5550
mp 31821 32874 5550
mp 32141 32144 32875
mp 32127 32140 32876
= 19891 151
imp 32878 92
all 32879
imp 32880 92
= 32119 18844
imp 32882 92
all 32883
imp 32884 92
= 32132 19178
imp 32886 92
all 32887
imp 32888 92
+ 19178 0
= 32890 8
imp 32891 92
all 32892
imp 32893 92
imp 32894 32136
imp 32889 32895
+ 12237 0
= 32897 20
imp 32898 92
all 32899
imp 32900 92
= 32897 8
imp 32902 92
all 32903
imp 32904 92
imp 132 32905
imp 32901 32906
all 32907
spec 149 67 5550
spec 32908 14899 32909
spec 32896 136 32910
= 32132 6698
imp 32912 92
all 32913
imp 32914 92
imp 145 32915
imp 32108 32916
= 641 19152
imp 32918 92
all 32919
imp 32920 92
imp 132 32921
imp 9912 32922
all 32923
spec 180 1056 24639
spec 32924 8 32925
spec 32917 20 32926
imp 6379 1890
imp 32381 215
imp 32929 92
imp 32928 32930
imp 32931 92
imp 32932 13028
= 28 1241
imp 32934 92
all 32935
imp 32936 92
imp 32937 13025
= 6426 20
imp 32939 92
all 32940
imp 32941 92
imp 32942 215
imp 32943 92
imp 32938 32944
imp 32945 92
imp 32946 6343
all 32947
spec 3326 1056 5550
spec 32948 733 32949
spec 32933 0 32950
mp 32102 32951 5550
mp 5058 32927 32952
imp 28243 1639
imp 32954 92
imp 32955 92
imp 823 32956
imp 32957 92
imp 32958 92
all 32959
imp 32960 92
imp 32961 92
all 32962
imp 32963 92
imp 32407 2890
imp 32965 92
imp 32966 92
imp 2970 32967
imp 32968 92
imp 32969 92
all 32970
imp 32971 92
imp 32972 92
all 32973
imp 32974 92
imp 1824 28308
all 32976
all 32977
imp 32978 13820
imp 32979 92
imp 32980 92
imp 823 32981
imp 32982 92
imp 32983 92
all 32984
imp 32985 92
imp 32986 92
all 32987
imp 32988 92
imp 32989 145
imp 32975 32990
imp 32535 3371
imp 32992 92
imp 32993 92
imp 1969 32994
imp 32995 92
imp 32996 92
all 32997
imp 32998 92
imp 32999 92
all 33000
imp 33001 92
imp 2227 28450
all 33003
all 33004
imp 33005 13496
imp 33006 92
imp 33007 92
imp 823 33008
imp 33009 92
imp 33010 92
all 33011
imp 33012 92
imp 33013 92
all 33014
imp 33015 92
imp 33016 132
imp 33002 33017
all 33018
spec 33019 8 5550
spec 32991 20 33020
mp 31821 33021 5550
mp 32964 33022 5550
mp 935 32953 33023
mp 32885 32911 33024
= 14899 136
= 18844 0
imp 33027 32894
spec 134 14899 5550
spec 33028 136 33029
subst 18965 14899 18855 18875 18967
imp 20752 28099
all 33032
all 33033
imp 20803 92
imp 33034 33035
imp 33036 92
imp 33037 92
imp 823 33038
imp 33039 92
imp 33040 92
all 33041
imp 33042 92
imp 33043 92
all 33044
imp 33045 92
= 2910 1830
imp 33047 92
all 33048
imp 33049 92
+ 1835 1056
= 20 33051
imp 33052 92
all 33053
imp 33054 92
imp 33055 92
imp 33050 33056
imp 33057 92
imp 33058 92
imp 32978 33059
imp 33060 92
imp 33061 92
imp 823 33062
imp 33063 92
imp 33064 92
all 33065
imp 33066 92
imp 33067 92
all 33068
imp 33069 92
imp 2633 28308
all 33071
all 33072
= 545 2639
imp 33074 92
all 33075
imp 33076 92
+ 2644 136
= 20 33078
imp 33079 92
all 33080
imp 33081 92
imp 33082 92
imp 33077 33083
imp 33084 92
imp 33085 92
imp 33073 33086
imp 33087 92
imp 33088 92
imp 823 33089
imp 33090 92
imp 33091 92
all 33092
imp 33093 92
imp 33094 92
all 33095
imp 33096 92
= 0 18921
imp 33097 33098
imp 33070 33099
imp 33005 2247
imp 33101 92
imp 33102 92
imp 823 33103
imp 33104 92
imp 33105 92
all 33106
imp 33107 92
imp 33108 92
all 33109
imp 33110 92
imp 2303 28450
all 33112
all 33113
= 545 2309
imp 33115 92
all 33116
imp 33117 92
+ 2314 136
= 20 33119
imp 33120 92
all 33121
imp 33122 92
imp 33123 92
imp 33118 33124
imp 33125 92
imp 33126 92
imp 33114 33127
imp 33128 92
imp 33129 92
imp 823 33130
imp 33131 92
imp 33132 92
all 33133
imp 33134 92
imp 33135 92
all 33136
imp 33137 92
= 0 1429
imp 33138 33139
imp 33111 33140
all 33141
imp 1428 28522
all 33143
all 33144
imp 33145 1499
imp 33146 92
imp 33147 92
imp 823 33148
imp 33149 92
imp 33150 92
all 33151
imp 33152 92
imp 33153 92
all 33154
imp 33155 92
imp 3331 28522
all 33157
all 33158
imp 33159 3350
imp 33160 92
imp 33161 92
imp 823 33162
imp 33163 92
imp 33164 92
all 33165
imp 33166 92
imp 33167 92
all 33168
imp 33169 92
= 0 1517
imp 33170 33171
imp 33156 33172
all 33173
all 33174
spec 3368 1056 5550
spec 33175 733 33176
spec 33142 20 33177
spec 33100 136 33178
mp 32964 33179 5550
mp 33046 33180 5550
subst 10324 18855 14899 33031 33181
subst 9606 136 14899 33182 14108
mp 33026 33030 33183
mp 32881 33025 33184
mp 32123 32877 33185
mp 3161 5550 33186
intro 33187
gen 33188
mp 32104 32118 33189
intro 33190
dne 33191
mp 156 5550 33192
intro 33193
gen 33194
mp 32046 32093 33195
intro 33196
dne 33197
mp 141 5550 33198
intro 33199
gen 33200
mp 32025 32044 33201
intro 33202
dne 33203
intro 33204
intro 33205
gen 33206
gen 33207
intro 33208
gen 33209
mp 31905 32023 33210
gen 33211
mp 3388 31874 33212
intro 33213
s 17428
+ 33215 0
= 33216 3336
imp 33217 92
all 33218
imp 33219 92
+ 3341 17428
= 20 33221
imp 33222 92
all 33223
imp 33224 92
imp 33225 92
imp 33220 33226
imp 33227 92
imp 33228 92
imp 3334 33229
imp 33230 92
imp 33231 92
imp 823 33232
imp 33233 92
imp 33234 92
all 33235
imp 33236 92
imp 33237 92
all 33238
imp 33239 92
imp 22663 1532
all 33241
all 33242
imp 33243 22667
imp 33244 92
imp 33245 92
imp 823 33246
imp 33247 92
imp 33248 92
all 33249
imp 33250 92
imp 33251 92
all 33252
imp 33253 92
imp 33243 28907
imp 33255 92
imp 33256 92
imp 823 33257
imp 33258 92
imp 33259 92
all 33260
imp 33261 92
imp 33262 92
all 33263
imp 33264 92
imp 33265 128
imp 33254 33266
imp 20720 28014
all 33268
all 33269
imp 33270 30950
imp 33271 92
imp 33272 92
imp 823 33273
imp 33274 92
imp 33275 92
all 33276
imp 33277 92
imp 33278 92
all 33279
imp 33280 92
imp 33270 22682
imp 33282 92
imp 33283 92
imp 823 33284
imp 33285 92
imp 33286 92
all 33287
imp 33288 92
imp 33289 92
all 33290
imp 33291 92
imp 33292 128
imp 33281 33293
all 33294
imp 1428 28099
all 33296
all 33297
imp 33298 1499
imp 33299 92
imp 33300 92
imp 823 33301
imp 33302 92
imp 33303 92
all 33304
imp 33305 92
imp 33306 92
all 33307
imp 33308 92
imp 33298 1463
imp 33310 92
imp 33311 92
imp 823 33312
imp 33313 92
imp 33314 92
all 33315
imp 33316 92
imp 33317 92
all 33318
imp 33319 92
imp 33320 128
imp 33309 33321
all 33322
all 33323
spec 1515 136 5550
spec 33324 192 33325
spec 33295 0 33326
spec 33267 3362 33327
mp 3361 33328 5550
s 18921
+ 33330 0
= 33331 20456
imp 33332 92
all 33333
imp 33334 92
+ 20461 18921
= 20 33336
imp 33337 92
all 33338
imp 33339 92
imp 33340 92
imp 33335 33341
imp 33342 92
imp 33343 92
imp 33243 33344
imp 33345 92
imp 33346 92
imp 823 33347
imp 33348 92
imp 33349 92
all 33350
imp 33351 92
imp 33352 92
all 33353
imp 33354 92
imp 27977 33355
imp 1311 28014
all 33357
all 33358
s 19205
+ 33360 0
= 33361 1320
imp 33362 92
all 33363
imp 33364 92
+ 1325 19205
= 20 33366
imp 33367 92
all 33368
imp 33369 92
imp 33370 92
imp 33365 33371
imp 33372 92
imp 33373 92
imp 33359 33374
imp 33375 92
imp 33376 92
imp 823 33377
imp 33378 92
imp 33379 92
all 33380
imp 33381 92
imp 33382 92
all 33383
imp 33384 92
imp 32039 33385
all 33386
spec 1348 136 5550
spec 33387 20 33388
spec 33356 8 33389
mp 1510 33390 5550
mp 33240 33329 33391
intro 33392
intro 33393
gen 33394
gen 33395
gen 33396
gen 33397
mp 3369 33214 33398
intro 33399
imp 141 92
= 16 20
spec 885 8 5550
= 19671 0
mp 3060 5550 5550
intro 33405
intro 33406
mp 3063 5550 33407
intro 33408
dne 33409
imp 1154 92
imp 33411 924
spec 230 20 5550
spec 33412 8 33413
mp 33401 33414 5550
mp 935 33410 33415
spec 17 8 21991
subst 33404 11 20 33416 33417
mp 33402 33403 33418
intro 33419
mp 887 5550 33420
intro 33421
mp 3061 5550 5550
intro 33423
intro 33424
mp 3063 5550 33425
intro 33426
dne 33427
mp 141 33428 5550
subst 425 0 1 33429 10059
subst 924 1 0 33430 17904
mp 887 5550 33431
intro 33432
mp 33401 33422 33433
intro 33434
dne 33435
intro 33436
gen 33437
gen 33438
gen 33439
mp 3327 33400 33440
intro 33441
= 136 72
imp 2888 92
all 33444
imp 14197 215
= 1818 1820
imp 13565 2455
imp 33448 92
imp 33449 92
imp 33447 33450
imp 33451 92
imp 33452 92
all 33453
imp 33454 92
imp 33455 92
all 33456
imp 33457 92
imp 33458 92
all 33459
imp 33460 92
imp 33461 92
all 33462
imp 33463 92
imp 32108 33464
imp 33465 92
imp 33446 33466
imp 33467 92
imp 33468 92
all 33469
imp 33470 92
spec 2757 733 5550
spec 33471 151 33472
= 151 640
= 7717 3558
imp 33475 92
all 33476
imp 33477 92
imp 33478 215
+ 3558 0
= 33480 1208
imp 33481 92
all 33482
imp 33483 92
+ 3176 136
= 33485 1820
imp 32585 2338
imp 33487 92
imp 33488 92
imp 13565 33489
imp 33490 92
imp 33491 92
imp 33486 33492
imp 33493 92
imp 33494 92
all 33495
imp 33496 92
imp 33497 92
all 33498
imp 33499 92
imp 33500 92
all 33501
imp 33502 92
imp 33503 92
all 33504
imp 33505 92
imp 33484 33506
imp 33507 92
imp 33479 33508
imp 33509 92
imp 33510 92
all 33511
imp 14940 215
imp 13658 2455
imp 33514 92
imp 33515 92
imp 14028 33516
imp 33517 92
imp 33518 92
all 33519
imp 33520 92
imp 33521 92
all 33522
imp 33523 92
imp 33524 92
all 33525
imp 33526 92
imp 33527 92
all 33528
imp 33529 92
imp 32937 33530
imp 33531 92
imp 33513 33532
imp 33533 92
imp 33534 92
all 33535
imp 33536 92
spec 2757 1056 5550
spec 33537 11156 33538
= 733 758
* 5393 0
* 9851 8
= 33542 0
* 0 1307
* 20 33544
* 8 1658
* 136 33546
= 33547 0
* 20 12526
= 0 12626
* 136 4716
= 4536 33551
imp 13538 502
imp 13565 14167
imp 33554 92
imp 33555 92
imp 13541 33556
imp 33557 92
imp 33558 92
all 33559
imp 33560 92
imp 33561 92
all 33562
imp 33563 92
imp 33564 92
all 33565
imp 33566 92
imp 33567 92
all 33568
imp 33569 92
imp 6379 33570
imp 33571 92
imp 33553 33572
imp 33573 92
imp 32419 92
imp 32407 33575
imp 33576 92
imp 33577 92
imp 2970 33578
imp 33579 92
imp 33580 92
all 33581
imp 33582 92
imp 33583 92
all 33584
imp 33585 92
imp 32535 32242
imp 33587 92
imp 33588 92
imp 1969 33589
imp 33590 92
imp 33591 92
all 33592
imp 33593 92
imp 33594 92
all 33595
imp 33596 92
= 151 670
imp 31708 33598
imp 13620 33599
imp 33597 33600
imp 32696 32364
imp 33602 92
imp 33603 92
imp 13104 33604
imp 33605 92
imp 33606 92
all 33607
imp 33608 92
imp 33609 92
all 33610
imp 33611 92
imp 32407 32419
imp 2970 33613
imp 33612 33614
all 33615
= 13972 1941
imp 33617 92
all 33618
imp 33619 92
imp 33620 215
= 6901 1904
imp 33622 92
all 33623
imp 33624 92
= 6906 6234
imp 14006 6982
imp 33627 92
imp 33628 92
imp 33626 33629
imp 33630 92
imp 33631 92
all 33632
imp 33633 92
imp 33634 92
all 33635
imp 33636 92
imp 33637 92
all 33638
imp 33639 92
imp 33640 92
all 33641
imp 33642 92
imp 33625 33643
imp 33644 92
imp 33621 33645
imp 33646 92
imp 33647 2890
imp 33648 92
imp 33649 92
imp 6305 33650
imp 33651 92
imp 33652 92
all 33653
imp 33654 92
imp 33655 92
all 33656
imp 33657 92
imp 32535 2846
imp 1969 33659
imp 33658 33660
all 33661
all 33662
+ 6278 0
= 33664 1056
imp 33665 92
all 33666
imp 33667 92
imp 33668 215
= 1889 1933
imp 33670 92
all 33671
imp 33672 92
= 1894 6432
= 193 8254
imp 33675 92
all 33676
imp 33677 92
imp 33678 1618
all 33679
all 33680
* 30002 8
s 33682
= 1622 33683
imp 33684 92
all 33685
imp 33686 92
* 0 33683
+ 33688 733
= 20 33689
imp 33690 92
all 33691
imp 33692 92
imp 33693 92
imp 33687 33694
imp 33695 92
imp 33696 92
imp 33681 33697
imp 33698 92
imp 33699 92
imp 823 33700
imp 33701 92
imp 33702 92
all 33703
imp 33704 92
imp 33705 92
all 33706
imp 33707 92
imp 33708 2867
imp 33709 92
imp 33710 92
imp 33674 33711
imp 33712 92
imp 33713 92
all 33714
imp 33715 92
imp 33716 92
all 33717
imp 33718 92
imp 33719 92
all 33720
imp 33721 92
imp 33722 92
all 33723
imp 33724 92
imp 33673 33725
imp 33726 92
imp 33669 33727
imp 33728 92
imp 33729 2890
imp 33730 92
imp 33731 92
imp 1879 33732
imp 33733 92
imp 33734 92
all 33735
imp 33736 92
imp 33737 92
all 33738
imp 33739 92
= 13909 151
imp 33741 92
all 33742
imp 33743 92
imp 33744 215
= 152 1941
imp 33746 92
all 33747
imp 33748 92
= 2187 1896
imp 13939 2824
imp 33751 92
imp 33752 92
imp 33750 33753
imp 33754 92
imp 33755 92
all 33756
imp 33757 92
imp 33758 92
all 33759
imp 33760 92
imp 33761 92
all 33762
imp 33763 92
imp 33764 92
all 33765
imp 33766 92
imp 33749 33767
imp 33768 92
imp 33745 33769
imp 33770 92
imp 33771 2846
imp 2820 33772
imp 33740 33773
all 33774
all 33775
all 33776
spec 2908 1063 5550
spec 33777 1056 33778
spec 33663 136 33779
spec 33616 20 33780
spec 33601 8 33781
mp 33586 33782 5550
mp 1855 33783 5550
mp 33574 33784 5550
subst 9606 136 72 33785 14108
* 733 640
= 33787 0
* 8 4721
= 0 33551
= 33551 0
* 12792 151
spec 12799 151 12800
* 640 733
= 33794 10622
refl 15156
law 33796
subst 33795 72 12792 12806 33797
= 0 33794
spec 12812 151 12813
subst 33799 15156 33549 33800 33797
subst 33791 15156 33792 33798 33801
subst 33791 33792 33789 33793 33802
refl 33549
law 33804
subst 33790 33549 33789 33803 33805
* 151 12792
* 733 4726
= 33808 0
* 20 1555
= 33810 73
refl 15164
law 33812
subst 33811 170 4721 17710 33813
* 4716 0
* 20 4536
= 33815 33816
spec 12689 151 12690
spec 33817 20 33818
= 15031 1475
refl 15020
law 33821
subst 33820 768 12526 17731 33822
= 0 15031
spec 20282 20 20288
subst 33824 15020 33807 33825 33822
subst 33809 15020 15162 33823 33826
subst 33809 15162 15164 33819 33827
subst 33809 15164 33789 33814 33828
= 33787 4536
* 151 72
refl 33831
law 33832
subst 33830 72 12792 12806 33833
subst 33788 33807 33789 33829 33834
subst 33788 33789 33549 33806 33835
subst 33552 72 136 33786 33836
subst 33550 758 33549 33837 12787
= 33547 670
imp 6379 13596
imp 32381 1887
imp 33841 92
imp 33840 33842
imp 33843 92
= 7717 1658
imp 33845 92
all 33846
imp 33847 92
imp 33848 215
= 1882 1208
imp 33850 92
all 33851
imp 33852 92
= 26281 1820
imp 13565 26357
imp 33855 92
imp 33856 92
imp 33854 33857
imp 33858 92
imp 33859 92
all 33860
imp 33861 92
imp 33862 92
all 33863
imp 33864 92
imp 33865 92
all 33866
imp 33867 92
imp 33868 92
all 33869
imp 33870 92
imp 33853 33871
imp 33872 92
imp 33849 33873
imp 33874 92
imp 13631 630
imp 6305 3107
imp 33877 92
imp 33878 92
imp 13658 33879
imp 33880 92
imp 33881 92
imp 13634 33882
imp 33883 92
imp 33884 92
all 33885
imp 33886 92
imp 33887 92
all 33888
imp 33889 92
imp 33890 92
all 33891
imp 33892 92
imp 33893 92
all 33894
imp 33895 92
imp 6383 33896
imp 33897 92
imp 33876 33898
imp 33899 92
= 7840 1623
imp 33901 92
all 33902
imp 33903 92
imp 33904 502
= 26439 1941
imp 26511 2264
imp 33907 92
imp 33908 92
imp 13658 33909
imp 33910 92
imp 33911 92
imp 33906 33912
imp 33913 92
imp 33914 92
all 33915
imp 33916 92
imp 33917 92
all 33918
imp 33919 92
imp 33920 92
all 33921
imp 33922 92
imp 33923 92
all 33924
imp 33925 92
imp 15077 33926
imp 33927 92
imp 33905 33928
imp 33929 92
imp 6383 6376
imp 15073 215
imp 33932 92
imp 33931 33933
imp 33934 92
= 33546 73
imp 33935 33936
imp 33930 33937
imp 33900 33938
imp 13749 4638
imp 6504 6311
imp 33941 92
imp 33942 92
imp 13776 33943
imp 33944 92
imp 33945 92
imp 13752 33946
imp 33947 92
imp 33948 92
all 33949
imp 33950 92
imp 33951 92
all 33952
imp 33953 92
imp 33954 92
all 33955
imp 33956 92
imp 33957 92
all 33958
imp 33959 92
imp 6549 33960
imp 33961 92
imp 33940 33962
imp 33963 92
= 7940 1828
imp 33965 92
all 33966
imp 33967 92
imp 33968 502
= 26592 1904
imp 26666 2264
imp 33971 92
imp 33972 92
imp 13776 33973
imp 33974 92
imp 33975 92
imp 33970 33976
imp 33977 92
imp 33978 92
all 33979
imp 33980 92
imp 33981 92
all 33982
imp 33983 92
imp 33984 92
all 33985
imp 33986 92
imp 33987 92
all 33988
imp 33989 92
imp 15081 33990
imp 33991 92
imp 33969 33992
imp 33993 92
imp 6549 6380
imp 15126 215
imp 33996 92
imp 33995 33997
imp 33998 92
* 8 1623
= 34000 670
imp 33999 34001
imp 33994 34002
imp 33964 34003
all 34004
imp 13843 630
imp 6669 3107
imp 34007 92
imp 34008 92
imp 13870 34009
imp 34010 92
imp 34011 92
imp 13846 34012
imp 34013 92
imp 34014 92
all 34015
imp 34016 92
imp 34017 92
all 34018
imp 34019 92
imp 34020 92
all 34021
imp 34022 92
imp 34023 92
all 34024
imp 34025 92
imp 6715 34026
imp 34027 92
imp 34006 34028
imp 34029 92
= 13839 2231
imp 34031 92
all 34032
imp 34033 92
imp 34034 502
= 7940 1820
imp 34036 92
all 34037
imp 34038 92
+ 1905 136
= 34040 1933
= 448 29733
imp 34042 92
all 34043
imp 34044 92
+ 29738 151
= 20 34046
imp 34047 92
all 34048
imp 34049 92
imp 34050 92
imp 34045 34051
imp 34052 92
imp 34053 92
imp 29731 34054
imp 34055 92
imp 34056 92
imp 823 34057
imp 34058 92
imp 34059 92
all 34060
imp 34061 92
imp 34062 92
all 34063
imp 34064 92
imp 34065 2264
imp 34066 92
imp 34067 92
imp 13870 34068
imp 34069 92
imp 34070 92
imp 34041 34071
imp 34072 92
imp 34073 92
all 34074
imp 34075 92
imp 34076 92
all 34077
imp 34078 92
imp 34079 92
all 34080
imp 34081 92
imp 34082 92
all 34083
imp 34084 92
imp 34039 34085
imp 34086 92
imp 34035 34087
imp 34088 92
imp 6715 6546
= 6752 1598
imp 34091 92
all 34092
imp 34093 92
imp 34094 215
imp 34095 92
imp 34090 34096
imp 34097 92
* 8 1828
= 34099 73
imp 34098 34100
imp 34089 34101
imp 34030 34102
all 34103
all 34104
imp 33744 630
imp 13939 3110
imp 34107 92
imp 34108 92
imp 33750 34109
imp 34110 92
imp 34111 92
all 34112
imp 34113 92
imp 34114 92
all 34115
imp 34116 92
imp 34117 92
all 34118
imp 34119 92
imp 34120 92
all 34121
imp 34122 92
imp 33749 34123
imp 34124 92
imp 34106 34125
imp 34126 92
= 13909 447
imp 34128 92
all 34129
imp 34130 92
imp 34131 502
= 2298 1896
imp 13939 3135
imp 34134 92
imp 34135 92
imp 34133 34136
imp 34137 92
imp 34138 92
all 34139
imp 34140 92
imp 34141 92
all 34142
imp 34143 92
imp 34144 92
all 34145
imp 34146 92
imp 34147 92
all 34148
imp 34149 92
imp 8943 34150
imp 34151 92
imp 34132 34152
imp 34153 92
= 137 1820
imp 33749 34155
= 6901 151
imp 34157 92
all 34158
imp 34159 92
imp 34160 215
imp 34161 92
imp 34156 34162
imp 34163 92
imp 34164 3167
imp 34154 34165
imp 34127 34166
all 34167
all 34168
all 34169
spec 3174 1063 5550
spec 34170 1056 34171
spec 34105 8 34172
spec 34005 0 34173
spec 33939 151 34174
mp 33574 34175 5550
imp 14944 502
= 1596 1941
imp 1685 2264
imp 34179 92
imp 34180 92
imp 13658 34181
imp 34182 92
imp 34183 92
imp 34178 34184
imp 34185 92
imp 34186 92
all 34187
imp 34188 92
imp 34189 92
all 34190
imp 34191 92
imp 34192 92
all 34193
imp 34194 92
imp 34195 92
all 34196
imp 34197 92
imp 6343 34198
imp 34199 92
imp 34177 34200
imp 34201 92
= 3558 0
+ 54 1056
= 1658 0
spec 19463 54 19464
= 0 3558
s 15860
= 34208 217
add0 1056
law 34210
refl 32859
law 34212
subst 34209 32858 1056 34211 34213
addS 1056 1
law 34215
subst 34203 32859 1307 34214 34216
refl 3213
law 34218
subst 34207 3213 1307 34217 34219
subst 34205 3213 34204 34206 34220
refl 1307
law 34222
subst 11858 1307 34204 34221 34223
subst 34203 34204 1307 34224 34206
subst 34202 3213 1307 34225 5550
mp 33875 34176 34226
mp 33844 34227 5550
refl 33545
law 34229
subst 33839 33544 12526 34228 34230
subst 33548 33549 758 33838 34231
+ 13524 18856
= 0 33547
+ 0 18879
* 20 34235
+ 8 1276
* 136 34237
= 34238 0
+ 73 18924
+ 172 18925
= 34241 0
+ 13524 18924
+ 3362 18925
= 34244 16277
refl 34243
law 34246
subst 34245 18924 18856 18939 34247
+ 0 18925
= 34241 34249
refl 34240
law 34251
subst 34250 73 13524 14362 34252
subst 34242 34243 34233 34248 34253
* 136 11
+ 172 670
= 34255 34256
spec 12251 0 12252
spec 34257 18879 34258
subst 34239 34240 34233 34254 34259
= 33546 0
* 0 34204
+ 54 1063
* 8 34263
= 34264 0
+ 55 18879
+ 3394 1276
+ 0 1276
= 34267 34268
refl 34266
law 34270
subst 34269 55 0 10692 34271
spec 10699 1056 10700
subst 34265 34266 34235 34272 34273
= 33546 62
refl 33544
law 34276
subst 34275 1307 34204 34221 34277
subst 34261 34262 34235 34274 34278
subst 33839 33544 34235 34279 34230
subst 33548 34236 34233 34260 34280
subst 34234 33545 34233 34281 34230
+ 20 18855
* 34283 0
+ 136 18921
* 34285 8
= 34286 0
+ 73 18920
+ 172 18922
= 34289 0
+ 13524 18920
+ 3362 18922
= 34292 16277
refl 34291
law 34294
subst 34293 18920 18856 18952 34295
+ 0 18922
= 34289 34297
refl 34288
law 34299
subst 34298 73 13524 14362 34300
subst 34290 34291 34233 34296 34301
* 34285 0
+ 670 18946
= 34303 34304
spec 16296 18855 16297
spec 34305 0 34306
subst 34287 34288 34233 34302 34307
= 33542 67
= 9851 0
* 34204 20
* 34263 136
= 34312 0
+ 4035 14899
+ 5181 18844
= 34315 0
+ 20 14899
+ 136 18844
= 34318 137
refl 34317
law 34320
subst 34319 14899 18855 18875 34321
+ 0 18844
= 34315 34323
refl 34314
law 34325
subst 34324 4035 20 12302 34326
subst 34316 34317 34283 34322 34327
* 34263 0
+ 58 7830
= 34329 34330
spec 12314 1056 12315
spec 34331 20 34332
subst 34313 34314 34283 34328 34333
= 9851 1475
refl 5393
law 34336
subst 34335 1307 34204 34221 34337
subst 34310 34311 34283 34334 34338
refl 33541
law 34340
subst 34309 5393 34283 34339 34341
subst 33543 34284 34233 34308 34342
subst 33543 34233 33545 34282 34343
subst 33543 33545 758 34232 34344
= 193 10720
imp 34346 92
all 34347
imp 34348 92
imp 34349 1618
all 34350
all 34351
* 1828 733
s 34353
+ 34354 0
s 3224
* 34356 8
s 34357
= 34355 34358
imp 34359 92
all 34360
imp 34361 92
* 0 34358
+ 34363 34353
= 20 34364
imp 34365 92
all 34366
imp 34367 92
imp 34368 92
imp 34362 34369
imp 34370 92
imp 34371 92
imp 34352 34372
imp 34373 92
imp 34374 92
imp 823 34375
imp 34376 92
imp 34377 92
all 34378
imp 34379 92
imp 34380 92
all 34381
imp 34382 92
+ 21534 0
= 34384 3569
imp 34385 92
all 34386
imp 34387 92
+ 3574 21533
= 20 34389
imp 34390 92
all 34391
imp 34392 92
imp 34393 92
imp 34388 34394
imp 34395 92
imp 34396 92
imp 3566 34397
imp 34398 92
imp 34399 92
imp 823 34400
imp 34401 92
imp 34402 92
all 34403
imp 34404 92
imp 34405 92
all 34406
imp 34407 92
* 9851 0
= 1056 34409
imp 32240 34410
imp 34408 34411
imp 32507 34412
= 1241 62
imp 34414 92
imp 32657 34415
imp 34416 92
imp 34417 92
imp 32585 34418
imp 34419 92
imp 34420 92
all 34421
imp 34422 92
imp 34423 92
all 34424
imp 34425 92
imp 32362 32363
imp 32289 34427
imp 34426 34428
all 34429
= 13972 3235
imp 34431 92
all 34432
imp 34433 92
imp 34434 215
+ 3235 0
= 34436 1904
imp 34437 92
all 34438
imp 34439 92
+ 32310 136
= 34441 6234
+ 6908 54
= 193 34443
imp 34444 92
all 34445
imp 34446 92
imp 34447 1618
all 34448
all 34449
s 32435
* 34451 8
s 34452
= 448 34453
imp 34454 92
all 34455
imp 34456 92
* 0 34453
+ 34458 151
= 20 34459
imp 34460 92
all 34461
imp 34462 92
imp 34463 92
imp 34457 34464
imp 34465 92
imp 34466 92
imp 34450 34467
imp 34468 92
imp 34469 92
imp 823 34470
imp 34471 92
imp 34472 92
all 34473
imp 34474 92
imp 34475 92
all 34476
imp 34477 92
imp 34478 2338
imp 34479 92
imp 34480 92
imp 14006 34481
imp 34482 92
imp 34483 92
imp 34442 34484
imp 34485 92
imp 34486 92
all 34487
imp 34488 92
imp 34489 92
all 34490
imp 34491 92
imp 34492 92
all 34493
imp 34494 92
imp 34495 92
all 34496
imp 34497 92
imp 34440 34498
imp 34499 92
imp 34435 34500
imp 34501 92
imp 34502 2890
imp 34503 92
imp 34504 92
imp 32216 34505
imp 34506 92
imp 34507 92
all 34508
imp 34509 92
imp 34510 92
all 34511
imp 34512 92
imp 32494 2846
imp 3263 34514
imp 34513 34515
all 34516
all 34517
spec 33777 3213 33778
spec 34518 733 34519
spec 34430 5393 34520
spec 34413 0 34521
mp 32375 34522 5550
= 34384 3413
imp 34524 92
all 34525
imp 34526 92
+ 3418 21533
= 20 34528
imp 34529 92
all 34530
imp 34531 92
imp 34532 92
imp 34527 34533
imp 34534 92
imp 34535 92
imp 15773 34536
imp 34537 92
imp 34538 92
imp 823 34539
imp 34540 92
imp 34541 92
all 34542
imp 34543 92
imp 34544 92
all 34545
imp 34546 92
subst 34207 3213 34204 34206 34219
subst 34205 34204 3213 34548 34221
* 2231 136
s 34550
+ 34551 0
= 34552 2309
imp 34553 92
all 34554
imp 34555 92
+ 2314 34550
= 20 34557
imp 34558 92
all 34559
imp 34560 92
imp 34561 92
imp 34556 34562
imp 34563 92
imp 34564 92
imp 2306 34565
imp 34566 92
imp 34567 92
imp 823 34568
imp 34569 92
imp 34570 92
all 34571
imp 34572 92
imp 34573 92
all 34574
imp 34575 92
imp 13507 34576
spec 1812 1056 5550
spec 34577 20 34578
mp 1855 34579 5550
subst 34547 1307 3213 34549 34580
mp 34383 34523 34581
mp 33510 34582 5550
subst 17032 33541 758 34345 34583
mp 33540 5550 34584
intro 34585
gen 34586
mp 33512 33539 34587
intro 34588
dne 34589
mp 33474 5550 34590
intro 34591
gen 34592
mp 33445 33473 34593
intro 34594
dne 34595
mp 33443 5550 34596
intro 34597
gen 34598
mp 13467 13468 34599
intro 34600
dne 34601
intro 34602
intro 34603
intro 34604
gen 34605
gen 34606
gen 34607
gen 34608
gen 34609
mp 3323 33442 34610
intro 34611
imp 2181 92
+ 3166 5286
+ 73 5286
= 34614 34615
+ 9641 0
= 34617 18217
= 9641 172
imp 34618 34619
+ 11833 0
= 34621 11
= 11833 8
imp 34622 34623
all 34624
spec 43 3166 5550
spec 34625 73 34626
spec 34620 5286 34627
+ 9641 12145
= 34629 0
* 21 261
* 4364 447
= 34632 0
* 217 136
+ 172 12145
= 34634 34635
= 0 16292
mp 3157 5550 5550
intro 34638
intro 34639
mp 3164 5550 34640
intro 34641
dne 34642
imp 10454 92
imp 34644 9664
spec 357 151 5550
spec 34645 136 34646
mp 34613 34647 5550
mp 2186 34643 34648
refl 137
law 34650
subst 34637 137 151 34649 34651
subst 4895 151 137 34652 8560
s 16292
* 34654 136
= 34655 0
+ 13524 12227
= 0 34635
= 34635 0
+ 13524 5286
+ 3362 12145
= 34661 16277
refl 34660
law 34663
subst 34662 5286 12227 12283 34664
+ 0 12145
= 34635 34666
refl 34615
law 34668
subst 34667 73 13524 14362 34669
subst 34659 34660 34657 34665 34670
subst 34658 34615 34657 34671 34669
+ 54 19262
* 34673 20
+ 8 151
+ 54 34675
* 34676 136
= 34677 0
+ 13524 4726
+ 20 34679
+ 136 16277
+ 3362 137
= 34681 34682
spec 16328 13524 16329
spec 34683 4726 34684
* 19262 20
+ 4035 34686
* 34675 136
+ 5181 34688
= 34689 0
+ 20 34686
+ 136 34688
= 34692 137
= 34688 0
+ 13524 640
+ 3362 758
= 34696 16277
refl 34695
law 34698
subst 34697 640 4726 12296 34699
* 34675 0
+ 62 4568
= 34701 34702
spec 83 0 5550
spec 82 136 34704
spec 34703 20 34705
subst 34694 34695 34679 34700 34706
refl 34691
law 34708
subst 34693 34686 34679 34707 34709
+ 0 34688
= 34689 34711
refl 34687
law 34713
subst 34712 4035 20 12302 34714
subst 34690 34691 34680 34710 34715
* 34676 0
+ 58 34701
= 34717 34718
spec 12314 19262 12315
spec 34719 20 34720
subst 34678 34687 34680 34716 34721
subst 34678 34680 34657 34685 34722
= 34655 1475
s 137
= 34654 0
+ 19262 54
+ 34675 54
= 34728 0
+ 0 12230
spec 21973 136 21975
+ 0 12258
+ 8 3546
= 34733 11
refl 34732
law 34735
subst 34734 12258 12230 12262 34736
+ 34675 0
= 34738 16326
spec 25 136 22040
spec 34739 54 34740
subst 34729 34732 34730 34737 34741
subst 34729 34730 34673 34731 34742
s 19262
= 0 34728
+ 19262 1
s 34746
+ 34675 1
s 34748
= 34749 217
add0 19262
law 34751
refl 34747
law 34753
subst 34750 34746 19262 34752 34754
addS 19262 1
law 34756
subst 34729 34747 34744 34755 34757
refl 34727
law 34759
subst 34745 34727 34744 34758 34760
= 34654 217
spec 12260 0 12261
refl 34725
law 34764
subst 34762 137 19262 34763 34765
subst 34726 34744 34727 34761 34766
subst 34726 34727 34673 34743 34767
* 34725 20
refl 34769
law 34770
subst 34724 34725 34673 34768 34771
subst 34656 34674 34657 34723 34772
subst 34656 34657 34615 34672 34773
subst 34636 137 151 34653 34774
* 734 136
= 0 34776
= 21 1
imp 2368 34778
* 62 4963
= 34780 20
imp 34781 92
imp 1719 34782
imp 34783 92
imp 34784 92
imp 2334 34785
imp 34786 92
imp 34787 92
imp 2405 34788
imp 34789 92
imp 34790 92
imp 2370 34791
imp 34792 92
imp 34793 92
all 34794
imp 34795 92
imp 34796 92
all 34797
imp 34798 92
imp 34799 92
all 34800
imp 34801 92
imp 34802 92
all 34803
imp 34804 92
imp 738 34805
imp 34806 92
imp 34779 34807
imp 34808 92
* 0 447
= 34776 34810
imp 31115 34811
imp 31651 34812
* 0 734
= 1693 34814
imp 31166 34815
imp 31307 34816
all 34817
= 1659 3093
imp 29338 34819
imp 31393 34820
all 34821
all 34822
spec 3099 151 5550
spec 34823 136 34824
spec 34818 20 34825
spec 34813 21 34826
mp 3131 34827 5550
imp 31063 9529
* 62 4256
= 34830 20
imp 34831 92
imp 1719 34832
imp 34833 92
imp 34834 92
imp 26033 34835
imp 34836 92
imp 34837 92
imp 28683 34838
imp 34839 92
imp 34840 92
imp 31069 34841
imp 34842 92
imp 34843 92
all 34844
imp 34845 92
imp 34846 92
all 34847
imp 34848 92
imp 34849 92
all 34850
imp 34851 92
imp 34852 92
all 34853
imp 34854 92
imp 31068 34855
imp 34856 92
imp 34829 34857
imp 34858 92
imp 31252 34859
imp 31651 34860
spec 31362 20 31448
spec 34861 8 34862
mp 3131 34863 5550
mp 3156 34864 5550
mp 34809 34828 34865
refl 16619
law 34867
subst 34777 16619 34631 34866 34868
subst 34633 16619 34615 34775 34869
+ 3362 12227
+ 8 34871
= 0 34632
* 19671 12230
* 19783 11128
= 34875 0
+ 8 3362
+ 34877 12227
+ 20 4721
+ 34879 0
+ 4721 0
+ 20 34881
= 34880 34882
spec 16163 3362 16164
spec 34883 12227 34884
* 8 12230
+ 34886 12231
* 20 11128
+ 34888 12232
= 34889 0
+ 34877 12231
+ 34879 12232
= 34892 34880
refl 34891
law 34894
subst 34893 12231 12227 12255 34895
+ 0 12232
= 34889 34897
= 34888 0
+ 3394 3362
+ 12234 4721
+ 0 4721
= 34901 34902
spec 56 8 5550
refl 34900
law 34905
subst 34903 3394 8 34904 34906
* 20 255
+ 12234 73
= 34908 34909
all 34257
spec 77 8 5550
spec 34911 54 34912
spec 34910 136 34913
subst 34899 34900 34877 34907 34914
refl 34887
law 34916
subst 34898 34886 34877 34915 34917
subst 34890 34891 34878 34896 34918
* 19783 0
+ 73 670
= 34920 34921
* 159 0
+ 670 62
= 34923 34924
all 34925
spec 83 8 5550
spec 34926 20 34927
spec 34922 12230 34928
subst 34876 34887 34878 34919 34929
subst 34876 34878 34872 34885 34930
* 19671 261
* 19783 447
= 34933 34920
refl 34932
law 34935
subst 34934 261 12230 12279 34936
= 34632 34810
spec 19263 8 19264
refl 34631
law 34940
subst 34938 21 19671 34939 34941
subst 34633 34932 34874 34937 34942
subst 34633 34874 34872 34931 34943
subst 34873 34631 34872 34944 34941
+ 34877 5286
+ 34879 12145
= 34947 34880
refl 34946
law 34949
subst 34948 5286 12227 12283 34950
= 34629 34666
= 9641 0
= 9641 73
refl 3166
law 34955
subst 34954 261 12230 12279 34956
subst 34953 34886 34877 34915 34957
refl 34614
law 34959
subst 34952 3166 34877 34958 34960
subst 34630 34946 34878 34951 34961
subst 34630 34878 34872 34885 34962
subst 34630 34872 34631 34945 34963
subst 34630 34631 34615 34870 34964
mp 34616 34628 34965
mp 3167 5550 34966
intro 34967
= 9641 67
imp 2994 215
imp 2914 34970
= 1882 20
imp 34972 92
all 34973
imp 34974 92
imp 34975 215
= 28 1063
imp 34977 92
all 34978
imp 34979 92
imp 1932 2455
imp 34981 92
imp 34982 92
imp 15486 34983
imp 34984 92
imp 34985 92
all 34986
imp 34987 92
imp 34988 92
all 34989
imp 34990 92
imp 34991 92
all 34992
imp 34993 92
imp 34994 92
all 34995
imp 34996 92
imp 34980 34997
imp 34998 92
imp 34976 34999
imp 35000 92
imp 35001 215
imp 34975 35002
all 35003
spec 2480 151 5550
spec 35004 136 35005
spec 34971 20 35006
mp 2181 35007 5550
mp 3131 35008 5550
subst 668 20 1 35009 10336
* 1 8
= 34810 35011
imp 31252 215
imp 31229 35013
spec 35004 261 35005
spec 35014 8 35015
imp 9749 10454
imp 2914 35017
imp 132 14193
imp 34975 35019
all 35020
spec 149 447 5550
spec 35021 136 35022
spec 35018 261 35023
mp 2181 35024 5550
mp 9743 35025 11937
mp 2292 35016 35026
mp 3156 35027 5550
subst 580 8 1 35028 11713
* 1 447
= 35030 0
= 0 35011
spec 52 0 5550
refl 51
law 35034
subst 35032 51 1 35033 35035
* 1 12230
spec 52 12230 5550
= 35030 51
* 1 261
refl 35040
law 35041
subst 35039 261 12230 12279 35042
subst 35031 35037 1 35038 35043
subst 35031 1 51 35036 35044
subst 35012 1 8 35029 35045
subst 34969 1 20 35010 35046
mp 3167 5550 35047
intro 35048
mp 34613 34968 35049
intro 35050
dne 35051
intro 35052
intro 35053
intro 35054
gen 35055
gen 35056
gen 35057
gen 35058
gen 35059
mp 3175 34612 35060
intro 35061
imp 452 92
imp 7578 92
imp 35064 9635
spec 357 136 5550
spec 35065 20 35066
mp 35063 35067 5550
= 16619 3166
= 34776 9641
* 1307 151
= 35071 11833
* 1658 733
* 151 1307
= 35073 35074
= 72 217
imp 35076 92
all 35077
spec 222 62 5550
= 1 62
spec 12583 62 12584
spec 12988 0 12989
spec 13508 8 13509
mp 2536 35083 5550
mp 456 35082 35084
imp 13465 511
spec 2446 136 5550
spec 35086 0 35087
mp 1719 35088 5550
mp 511 35085 35089
mp 867 35081 35090
subst 16914 62 1 5550 16911
mp 35080 35091 35092
intro 35093
mp 103 35079 35094
* 1623 1056
* 733 1658
= 35096 35097
* 35096 217
* 35097 217
= 35099 35100
* 1828 1063
* 35102 217
* 1056 1623
* 35104 217
= 35103 35105
= 35102 35104
imp 35106 35107
* 2231 1208
* 35109 217
= 35110 245
= 35109 8
imp 35111 35112
all 35113
spec 253 35096 5550
spec 35114 35097 35115
spec 35108 0 35116
* 35102 0
* 35104 0
= 35118 35119
* 35102 640
= 35121 0
* 1623 18996
* 35097 72
* 1828 18997
= 35125 0
* 1623 136
* 1828 151
= 35128 0
* 1658 20
* 35130 8
* 35131 733
* 35127 20
* 35133 1056
= 35134 0
* 8 4716
* 20 17524
* 8 35137
+ 35136 35138
* 35104 640
= 0 35140
= 35140 0
+ 733 17524
* 35143 12792
* 1056 1208
+ 1056 35145
* 35146 4726
= 35147 0
* 733 12792
* 17524 12792
+ 35149 35150
* 1056 4726
* 35145 4726
+ 35152 35153
= 35154 0
+ 35136 35150
* 20 17414
+ 35157 35153
+ 35157 0
= 35158 35159
= 35153 0
* 8 18991
* 733 35162
* 20 19205
* 1056 35164
= 35165 0
* 733 18991
* 8 35167
* 1056 19205
* 20 35169
= 35170 73
= 35169 0
* 4716 1063
* 17414 0
* 136 7703
= 35174 35175
spec 12647 733 12648
spec 35176 1063 35177
* 6362 1063
* 6391 1208
= 35180 19236
= 7703 18879
spec 69 733 5550
spec 35182 20 35183
refl 35179
law 35185
subst 35181 6362 4716 35184 35186
= 0 35180
* 6391 0
* 1056 670
= 35189 35190
all 18896
spec 89 733 5550
spec 35192 20 35193
spec 35191 1063 35194
subst 35188 35179 35167 35195 35186
subst 35172 35179 35173 35187 35196
subst 35172 35173 35137 35178 35197
refl 35168
law 35199
subst 35171 35167 35137 35198 35200
* 828 18991
= 18920 18940
spec 12689 733 12690
spec 35203 18991 35204
* 4534 18991
* 14899 19205
* 0 19205
= 35207 35208
spec 35182 8 35183
refl 35206
law 35211
subst 35209 4534 828 35210 35212
= 0 35207
= 17572 18837
spec 35192 8 35193
spec 35215 18991 35216
subst 35214 35206 35163 35217 35212
subst 35166 35206 35202 35213 35218
subst 35166 35202 35168 35205 35219
subst 35166 35168 35138 35201 35220
* 1063 12792
* 733 35222
* 1208 4726
* 1056 35224
= 35225 7703
= 35224 0
* 8 19008
* 20 19185
= 35229 73
refl 35228
law 35231
subst 35230 19008 18991 19239 35232
* 1276 20
* 19323 0
* 20 7925
= 35235 35236
spec 12689 1063 12690
spec 35237 20 35238
* 6533 20
* 19180 136
= 35241 1475
refl 35240
law 35243
subst 35242 6533 1276 19363 35244
= 0 35241
* 19180 0
* 1208 73
= 35247 35248
* 19152 0
* 1241 62
= 35250 35251
all 35252
spec 89 1063 5550
spec 35253 8 35254
spec 35249 20 35255
subst 35246 35240 35222 35256 35244
subst 35227 35240 35234 35245 35257
subst 35227 35234 35228 35239 35258
subst 35227 35228 35162 35233 35259
refl 35223
law 35261
subst 35226 35222 35162 35260 35262
* 35145 0
* 1056 7925
= 35264 35265
spec 35192 1063 35193
spec 35266 12792 35267
subst 35161 35223 35163 35263 35268
subst 35161 35163 35138 35221 35269
refl 35156
law 35271
subst 35160 35150 35138 35270 35272
+ 0 35153
= 35154 35274
= 35152 0
* 8 6362
* 20 6391
= 35278 73
refl 35277
law 35280
subst 35279 6362 4716 35184 35281
* 828 20
spec 35203 20 35204
* 4534 20
* 14899 136
= 35286 1475
refl 35285
law 35288
subst 35287 4534 828 35210 35289
= 0 35286
spec 35215 20 35216
subst 35291 35285 35149 35292 35289
subst 35276 35285 35283 35290 35293
subst 35276 35283 35277 35284 35294
subst 35276 35277 35136 35282 35295
refl 35151
law 35297
subst 35275 35149 35136 35296 35298
subst 35155 35156 35139 35273 35299
* 35146 0
+ 7703 35264
= 35301 35302
* 13420 0
+ 7830 62
= 35304 35305
all 35306
spec 83 733 5550
spec 35307 17524 35308
spec 35303 12792 35309
subst 35148 35151 35139 35300 35310
* 35143 72
* 35146 640
= 35313 35301
refl 35312
law 35315
subst 35314 72 12792 12806 35316
= 35140 14545
= 35104 0
* 733 34263
+ 54 1208
* 1056 35321
= 35322 0
+ 28175 17524
+ 10010 35145
+ 0 35145
= 35325 35326
spec 56 733 5550
refl 35324
law 35329
subst 35327 28175 733 35328 35330
* 1056 255
+ 10010 7703
= 35332 35333
spec 19997 54 19998
spec 35334 1063 35335
subst 35323 35324 35143 35331 35336
= 35104 7703
= 1623 0
+ 0 1208
= 6228 35340
spec 18 1063 5550
spec 35341 54 35342
= 0 3184
= 3184 0
s 10174
= 35346 217
add0 1063
law 35348
refl 34208
law 35350
subst 35347 15860 1063 35349 35351
addS 1063 1
law 35353
subst 35345 34208 1658 35352 35354
refl 3558
law 35356
subst 35344 3558 1658 35355 35357
subst 35339 3558 34263 35343 35358
refl 35097
law 35360
subst 35338 1658 34263 35359 35361
subst 35319 35320 35143 35337 35362
refl 35124
law 35364
subst 35318 35097 35143 35363 35365
subst 35142 35312 35144 35317 35366
subst 35142 35144 35139 35311 35367
subst 35141 35124 35139 35368 35365
+ 12792 35162
* 35370 733
+ 4726 35164
* 35372 1056
= 35373 0
* 12792 733
* 35162 733
+ 35375 35376
* 4726 1056
* 35164 1056
+ 35378 35379
= 35380 0
+ 35136 35376
+ 35157 35379
= 35383 35159
= 35379 0
* 18991 733
* 8 35386
* 19205 1056
* 20 35388
= 35389 73
= 35388 0
* 20 28371
* 136 3621
= 35393 670
spec 19237 733 19238
refl 35392
law 35396
subst 35394 28371 17524 35395 35397
* 19205 0
* 136 7925
= 35399 35400
spec 12647 1063 12648
spec 35401 733 35402
subst 35391 35392 35137 35398 35403
refl 35387
law 35405
subst 35390 35386 35137 35404 35406
* 35164 0
* 20 35399
= 35408 35409
spec 12689 18991 12690
spec 35410 733 35411
subst 35385 35387 35138 35407 35412
refl 35382
law 35414
subst 35384 35376 35138 35413 35415
+ 0 35379
= 35380 35417
spec 12799 733 12800
refl 35377
law 35420
subst 35418 35375 35136 35419 35421
subst 35381 35382 35139 35416 35422
* 35372 0
+ 12797 35408
= 35424 35425
+ 12237 8
* 35427 0
+ 12656 62
= 35428 35429
all 35430
spec 83 12792 5550
spec 35431 35162 35432
spec 35426 733 35433
subst 35374 35377 35139 35423 35434
= 35134 18879
= 35133 0
+ 20 18991
* 35438 8
+ 136 19205
* 35440 20
= 35441 0
* 18991 8
+ 72 35443
* 19205 20
+ 640 35445
= 35446 0
+ 12792 35443
+ 4726 35445
= 35449 32132
= 35445 0
* 20 1276
* 136 19323
= 35453 0
* 12792 1063
spec 12799 1063 12800
* 72 1063
* 640 1208
= 35458 19236
refl 35457
law 35460
subst 35459 72 12792 12806 35461
= 0 35458
spec 12812 1063 12813
subst 35463 35457 35452 35464 35461
subst 35454 35457 35455 35462 35465
subst 35454 35455 35162 35456 35466
* 20 6533
* 136 19180
= 35469 670
refl 35468
law 35471
subst 35470 6533 1276 19363 35472
spec 35401 8 35402
subst 35451 35468 35452 35473 35474
subst 35451 35452 35162 35467 35475
refl 35448
law 35477
subst 35450 35443 35162 35476 35478
+ 0 35445
= 35446 35480
refl 35444
law 35482
subst 35481 72 12792 12806 35483
subst 35447 35448 35370 35479 35484
* 35440 0
+ 670 35399
= 35486 35487
spec 16296 18991 16297
spec 35488 8 35489
subst 35442 35444 35370 35485 35490
= 35133 13524
= 35127 0
* 34263 20
* 35321 136
= 35495 0
+ 4035 19008
+ 5181 19185
= 35498 0
+ 20 19008
+ 136 19185
= 35501 137
refl 35500
law 35503
subst 35502 19008 18991 19239 35504
= 35498 19243
refl 35497
law 35507
subst 35506 4035 20 12302 35508
subst 35499 35500 35438 35505 35509
* 35321 0
+ 58 7925
= 35511 35512
spec 12314 1063 12315
spec 35513 20 35514
subst 35496 35497 35438 35510 35515
= 35127 1475
refl 35130
law 35518
subst 35517 1658 34263 35359 35519
subst 35493 35494 35438 35516 35520
refl 35131
law 35522
subst 35492 35130 35438 35521 35523
subst 35437 35439 35370 35491 35524
refl 35132
law 35526
subst 35436 35131 35370 35525 35527
subst 35135 35371 35139 35435 35528
subst 35135 35139 35124 35369 35529
= 0 35134
* 2231 733
s 35532
+ 35533 0
= 35534 2309
imp 35535 92
all 35536
imp 35537 92
+ 2314 35532
= 20 35539
imp 35540 92
all 35541
imp 35542 92
imp 35543 92
imp 35538 35544
imp 35545 92
imp 35546 92
imp 2306 35547
imp 35548 92
imp 35549 92
imp 823 35550
imp 35551 92
imp 35552 92
all 35553
imp 35554 92
imp 35555 92
all 35556
imp 35557 92
* 2196 1056
s 35559
+ 35560 0
= 35561 2380
imp 35562 92
all 35563
imp 35564 92
+ 2385 35559
= 20 35566
imp 35567 92
all 35568
imp 35569 92
imp 35570 92
imp 35565 35571
imp 35572 92
imp 35573 92
imp 2377 35574
imp 35575 92
imp 35576 92
imp 823 35577
imp 35578 92
imp 35579 92
all 35580
imp 35581 92
imp 35582 92
all 35583
imp 35584 92
+ 1658 151
= 35586 1623
= 29341 1623
imp 35588 92
all 35589
imp 35590 92
imp 35591 13539
= 7717 1828
imp 35593 92
all 35594
imp 35595 92
= 26439 1942
imp 26511 13571
imp 35598 92
imp 35599 92
imp 29375 35600
imp 35601 92
imp 35602 92
imp 35597 35603
imp 35604 92
imp 35605 92
all 35606
imp 35607 92
imp 35608 92
all 35609
imp 35610 92
imp 35611 92
all 35612
imp 35613 92
imp 35614 92
all 35615
imp 35616 92
imp 35596 35617
imp 35618 92
imp 35592 35619
imp 35620 92
= 29714 1828
imp 35622 92
all 35623
imp 35624 92
imp 35625 13632
= 7840 2231
imp 35627 92
all 35628
imp 35629 92
= 26592 1905
imp 26666 13664
imp 35632 92
imp 35633 92
imp 29758 35634
imp 35635 92
imp 35636 92
imp 35631 35637
imp 35638 92
imp 35639 92
all 35640
imp 35641 92
imp 35642 92
all 35643
imp 35644 92
imp 35645 92
all 35646
imp 35647 92
imp 35648 92
all 35649
imp 35650 92
imp 35630 35651
imp 35652 92
imp 35626 35653
imp 35654 92
+ 1623 733
= 35656 1828
* 1942 1063
s 35658
+ 35659 0
= 35660 26176
imp 35661 92
all 35662
imp 35663 92
+ 26181 35658
= 20 35665
imp 35666 92
all 35667
imp 35668 92
imp 35669 92
imp 35664 35670
imp 35671 92
imp 35672 92
imp 26174 35673
imp 35674 92
imp 35675 92
imp 823 35676
imp 35677 92
imp 35678 92
all 35679
imp 35680 92
imp 35681 92
all 35682
imp 35683 92
* 35127 0
* 35685 1056
= 35686 35128
imp 13738 35687
imp 35585 35688
imp 35684 35689
imp 35657 35690
imp 35655 35691
= 29888 2231
imp 35693 92
all 35694
imp 35695 92
imp 35696 13750
= 7940 2196
imp 35698 92
all 35699
imp 35700 92
= 34040 6278
imp 34065 13782
imp 35703 92
imp 35704 92
imp 29932 35705
imp 35706 92
imp 35707 92
imp 35702 35708
imp 35709 92
imp 35710 92
all 35711
imp 35712 92
imp 35713 92
all 35714
imp 35715 92
imp 35716 92
all 35717
imp 35718 92
imp 35719 92
all 35720
imp 35721 92
imp 35701 35722
imp 35723 92
imp 35697 35724
imp 35725 92
+ 1828 1056
= 35727 2231
* 1905 1208
s 35729
+ 35730 0
= 35731 26329
imp 35732 92
all 35733
imp 35734 92
+ 26334 35729
= 20 35736
imp 35737 92
all 35738
imp 35739 92
imp 35740 92
imp 35735 35741
imp 35742 92
imp 35743 92
imp 26326 35744
imp 35745 92
imp 35746 92
imp 823 35747
imp 35748 92
imp 35749 92
all 35750
imp 35751 92
imp 35752 92
all 35753
imp 35754 92
= 6306 35532
imp 13831 35756
imp 26201 35757
imp 35755 35758
imp 35728 35759
imp 35726 35760
all 35761
= 30060 2196
imp 35763 92
all 35764
imp 35765 92
imp 35766 13844
= 13839 1942
imp 35768 92
all 35769
imp 35770 92
+ 6278 136
= 35772 6477
= 448 29907
imp 35774 92
all 35775
imp 35776 92
+ 29912 151
= 20 35778
imp 35779 92
all 35780
imp 35781 92
imp 35782 92
imp 35777 35783
imp 35784 92
imp 35785 92
imp 29905 35786
imp 35787 92
imp 35788 92
imp 823 35789
imp 35790 92
imp 35791 92
all 35792
imp 35793 92
imp 35794 92
all 35795
imp 35796 92
imp 35797 13876
imp 35798 92
imp 35799 92
imp 30104 35800
imp 35801 92
imp 35802 92
imp 35773 35803
imp 35804 92
imp 35805 92
all 35806
imp 35807 92
imp 35808 92
all 35809
imp 35810 92
imp 35811 92
all 35812
imp 35813 92
imp 35814 92
all 35815
imp 35816 92
imp 35771 35817
imp 35818 92
imp 35767 35819
imp 35820 92
+ 2231 1063
= 35822 2196
imp 13507 1971
imp 26354 35824
imp 29285 35825
imp 35823 35826
imp 35821 35827
all 35828
all 35829
+ 26327 0
= 35831 1942
imp 35832 92
all 35833
imp 35834 92
= 1241 1
imp 35835 35836
= 13909 1905
imp 35838 92
all 35839
imp 35840 92
+ 6477 136
= 35842 6642
s 7057
= 193 35844
imp 35845 92
all 35846
imp 35847 92
imp 35848 1618
all 35849
all 35850
* 29828 8
s 35852
= 1622 35853
imp 35854 92
all 35855
imp 35856 92
* 0 35853
+ 35858 733
= 20 35859
imp 35860 92
all 35861
imp 35862 92
imp 35863 92
imp 35857 35864
imp 35865 92
imp 35866 92
imp 35851 35867
imp 35868 92
imp 35869 92
imp 823 35870
imp 35871 92
imp 35872 92
all 35873
imp 35874 92
imp 35875 92
all 35876
imp 35877 92
= 448 30079
imp 35879 92
all 35880
imp 35881 92
+ 30084 151
= 20 35883
imp 35884 92
all 35885
imp 35886 92
imp 35887 92
imp 35882 35888
imp 35889 92
imp 35890 92
imp 30077 35891
imp 35892 92
imp 35893 92
imp 823 35894
imp 35895 92
imp 35896 92
all 35897
imp 35898 92
imp 35899 92
all 35900
imp 35901 92
* 62 1904
= 35903 20
imp 35904 92
imp 1719 35905
imp 35906 92
imp 35907 92
imp 35902 35908
imp 35909 92
imp 35910 92
imp 35878 35911
imp 35912 92
imp 35913 92
imp 35843 35914
imp 35915 92
imp 35916 92
all 35917
imp 35918 92
imp 35919 92
all 35920
imp 35921 92
imp 35922 92
all 35923
imp 35924 92
imp 35925 92
all 35926
imp 35927 92
imp 35841 35928
imp 35929 92
imp 35837 35930
imp 35931 92
imp 1719 13567
imp 26511 35933
imp 29375 35934
imp 35597 35935
imp 35932 35936
all 35937
all 35938
all 35939
+ 26484 0
= 35941 1905
imp 35942 92
all 35943
imp 35944 92
imp 35945 1887
= 13972 6278
imp 35947 92
all 35948
imp 35949 92
+ 6642 136
= 35951 6803
s 8254
= 193 35953
imp 35954 92
all 35955
imp 35956 92
imp 35957 1618
all 35958
all 35959
* 30003 8
s 35961
= 1622 35962
imp 35963 92
all 35964
imp 35965 92
* 0 35962
+ 35967 733
= 20 35968
imp 35969 92
all 35970
imp 35971 92
imp 35972 92
imp 35966 35973
imp 35974 92
imp 35975 92
imp 35960 35976
imp 35977 92
imp 35978 92
imp 823 35979
imp 35980 92
imp 35981 92
all 35982
imp 35983 92
imp 35984 92
all 35985
imp 35986 92
= 448 35853
imp 35988 92
all 35989
imp 35990 92
+ 35858 151
= 20 35992
imp 35993 92
all 35994
imp 35995 92
imp 35996 92
imp 35991 35997
imp 35998 92
imp 35999 92
imp 35851 36000
imp 36001 92
imp 36002 92
imp 823 36003
imp 36004 92
imp 36005 92
all 36006
imp 36007 92
imp 36008 92
all 36009
imp 36010 92
imp 36011 1975
imp 36012 92
imp 36013 92
imp 35987 36014
imp 36015 92
imp 36016 92
imp 35952 36017
imp 36018 92
imp 36019 92
all 36020
imp 36021 92
imp 36022 92
all 36023
imp 36024 92
imp 36025 92
all 36026
imp 36027 92
imp 36028 92
all 36029
imp 36030 92
imp 35950 36031
imp 36032 92
imp 35946 36033
imp 36034 92
imp 26666 2164
imp 29758 36036
imp 35631 36037
imp 36035 36038
all 36039
all 36040
all 36041
all 36042
+ 26639 0
= 36044 1056
imp 36045 92
all 36046
imp 36047 92
imp 36048 1887
= 1889 6477
imp 36050 92
all 36051
imp 36052 92
= 1894 6952
s 8376
= 193 36055
imp 36056 92
all 36057
imp 36058 92
imp 36059 1618
all 36060
all 36061
s 35844
* 36063 8
s 36064
= 1622 36065
imp 36066 92
all 36067
imp 36068 92
* 0 36065
+ 36070 733
= 20 36071
imp 36072 92
all 36073
imp 36074 92
imp 36075 92
imp 36069 36076
imp 36077 92
imp 36078 92
imp 36062 36079
imp 36080 92
imp 36081 92
imp 823 36082
imp 36083 92
imp 36084 92
all 36085
imp 36086 92
imp 36087 92
all 36088
imp 36089 92
imp 36090 1978
imp 36091 92
imp 36092 92
imp 36054 36093
imp 36094 92
imp 36095 92
all 36096
imp 36097 92
imp 36098 92
all 36099
imp 36100 92
imp 36101 92
all 36102
imp 36103 92
imp 36104 92
all 36105
imp 36106 92
imp 36053 36107
imp 36108 92
imp 36049 36109
imp 36110 92
= 1818 6278
imp 29932 2165
imp 36112 36113
imp 36111 36114
all 36115
all 36116
all 36117
all 36118
all 36119
spec 2174 1623 5550
spec 36120 1658 36121
spec 36043 733 36122
spec 35940 151 36123
spec 35830 35127 36124
spec 35762 35130 36125
spec 35692 8 36126
mp 35621 36127 5550
= 35656 0
+ 1208 733
s 36130
= 36131 217
refl 4257
law 36133
subst 36132 4256 1208 5550 36134
+ 151 1063
+ 54 36136
= 0 36131
= 36131 0
+ 36136 54
+ 733 1208
+ 36141 54
= 36142 0
+ 151 34263
spec 10712 1063 10718
+ 151 3558
+ 733 3184
= 36147 2916
refl 36146
law 36149
subst 36148 3558 34263 35343 36150
+ 36141 0
+ 733 6228
= 36152 36153
spec 10737 1063 10738
spec 36154 54 36155
subst 36143 36146 36144 36151 36156
subst 36143 36144 36137 36145 36157
s 36136
= 0 36142
+ 36136 1
s 36161
+ 36141 1
s 36163
= 36164 217
add0 36136
law 36166
refl 36162
law 36168
subst 36165 36161 36136 36167 36169
addS 36136 1
law 36171
subst 36143 36162 36159 36170 36172
refl 36140
law 36174
subst 36160 36140 36159 36173 36175
spec 35341 151 35342
subst 36132 4256 36136 36177 36134
subst 36139 36159 36140 36176 36178
subst 36139 36140 36137 36158 36179
subst 36138 4257 36137 36180 36134
+ 34263 151
+ 35321 733
= 36183 0
+ 54 4256
+ 54 36130
= 36186 255
refl 36185
law 36188
subst 36187 4256 36136 36177 36189
+ 35321 0
+ 54 6228
= 36191 36192
spec 21982 1063 21983
spec 36193 151 36194
subst 36184 36185 36137 36190 36195
= 35656 11152
refl 35586
law 36198
subst 36197 1658 34263 35359 36199
subst 36129 36182 36137 36196 36200
subst 36129 36137 4257 36181 36201
subst 36129 4257 1623 36135 36202
mp 35587 36128 36203
= 2910 2198
imp 36205 92
all 36206
imp 36207 92
+ 2203 1056
= 20 36209
imp 36210 92
all 36211
imp 36212 92
imp 36213 92
imp 36208 36214
imp 36215 92
imp 36216 92
imp 2195 36217
imp 36218 92
imp 36219 92
imp 823 36220
imp 36221 92
imp 36222 92
all 36223
imp 36224 92
imp 36225 92
all 36226
imp 36227 92
imp 1940 30347
imp 36229 92
imp 36230 92
imp 823 36231
imp 36232 92
imp 36233 92
all 36234
imp 36235 92
imp 36236 92
all 36237
imp 36238 92
* 1942 136
s 36240
+ 36241 0
= 36242 26176
imp 36243 92
all 36244
imp 36245 92
+ 26181 36240
= 20 36247
imp 36248 92
all 36249
imp 36250 92
imp 36251 92
imp 36246 36252
imp 36253 92
imp 36254 92
imp 26174 36255
imp 36256 92
imp 36257 92
imp 823 36258
imp 36259 92
imp 36260 92
all 36261
imp 36262 92
imp 36263 92
all 36264
imp 36265 92
imp 36239 36266
spec 1812 1208 5550
spec 36267 136 36268
mp 36228 36269 5550
mp 35585 36204 36270
* 2196 136
s 36272
+ 36273 0
= 36274 2380
imp 36275 92
all 36276
imp 36277 92
+ 2385 36272
= 20 36279
imp 36280 92
all 36281
imp 36282 92
imp 36283 92
imp 36278 36284
imp 36285 92
imp 36286 92
imp 2377 36287
imp 36288 92
imp 36289 92
imp 823 36290
imp 36291 92
imp 36292 92
all 36293
imp 36294 92
imp 36295 92
all 36296
imp 36297 92
imp 15122 36298
spec 1812 1063 5550
spec 36299 20 36300
mp 2512 36301 5550
mp 35558 36271 36302
mp 1685 36303 5550
subst 35531 35132 35127 36304 35527
subst 35129 35132 35124 35530 36305
* 1828 0
= 35125 36307
= 4256 1208
= 36130 1241
= 1882 1944
imp 36311 92
all 36312
imp 36313 92
+ 1949 1063
= 20 36315
imp 36316 92
all 36317
imp 36318 92
imp 36319 92
imp 36314 36320
imp 36321 92
imp 36322 92
imp 1940 36323
imp 36324 92
imp 36325 92
imp 823 36326
imp 36327 92
imp 36328 92
all 36329
imp 36330 92
imp 36331 92
all 36332
imp 36333 92
* 670 1063
= 36335 151
imp 13738 36336
imp 36228 36337
imp 36334 36338
imp 36310 36339
imp 13806 36340
+ 1241 1056
= 36342 1598
= 7717 1907
imp 36344 92
all 36345
imp 36346 92
+ 1912 1208
= 20 36348
imp 36349 92
all 36350
imp 36351 92
imp 36352 92
imp 36347 36353
imp 36354 92
imp 36355 92
imp 1903 36356
imp 36357 92
imp 36358 92
imp 823 36359
imp 36360 92
imp 36361 92
all 36362
imp 36363 92
imp 36364 92
all 36365
imp 36366 92
= 1970 733
imp 13831 36368
imp 1969 36369
imp 36367 36370
imp 36343 36371
imp 13900 36372
all 36373
imp 13913 35836
imp 6830 35908
imp 36376 92
imp 36377 92
imp 13939 36378
imp 36379 92
imp 36380 92
imp 13915 36381
imp 36382 92
imp 36383 92
all 36384
imp 36385 92
imp 36386 92
all 36387
imp 36388 92
imp 36389 92
all 36390
imp 36391 92
imp 36392 92
all 36393
imp 36394 92
imp 6872 36395
imp 36396 92
imp 36375 36397
imp 36398 92
+ 1598 1063
= 36400 1820
imp 13507 13567
imp 13104 36402
imp 13565 36403
imp 36401 36404
imp 36399 36405
all 36406
all 36407
= 1598 1
imp 33620 36409
* 62 1933
= 36411 20
imp 36412 92
imp 1719 36413
imp 36414 92
imp 36415 92
imp 6979 36416
imp 36417 92
imp 36418 92
imp 14006 36419
imp 36420 92
imp 36421 92
imp 33626 36422
imp 36423 92
imp 36424 92
all 36425
imp 36426 92
imp 36427 92
all 36428
imp 36429 92
imp 36430 92
all 36431
imp 36432 92
imp 36433 92
all 36434
imp 36435 92
imp 33625 36436
imp 36437 92
imp 36410 36438
imp 36439 92
imp 1719 13660
imp 6305 36441
imp 13658 36442
imp 13634 36443
imp 36440 36444
all 36445
all 36446
all 36447
= 33664 1904
imp 36449 92
all 36450
imp 36451 92
imp 36452 1887
= 7049 1933
imp 36454 92
all 36455
imp 36456 92
= 7054 6432
imp 7129 1975
imp 36459 92
imp 36460 92
imp 33708 36461
imp 36462 92
imp 36463 92
imp 36458 36464
imp 36465 92
imp 36466 92
all 36467
imp 36468 92
imp 36469 92
all 36470
imp 36471 92
imp 36472 92
all 36473
imp 36474 92
imp 36475 92
all 36476
imp 36477 92
imp 36457 36478
imp 36479 92
imp 36453 36480
imp 36481 92
imp 6504 2164
imp 13776 36483
imp 13752 36484
imp 36482 36485
all 36486
all 36487
all 36488
all 36489
+ 6477 0
= 36491 1056
imp 36492 92
all 36493
imp 36494 92
imp 36495 1887
= 1889 1896
imp 36497 92
all 36498
imp 36499 92
= 1894 6598
= 193 8376
imp 36502 92
all 36503
imp 36504 92
imp 36505 1618
all 36506
all 36507
* 35844 8
s 36509
= 1622 36510
imp 36511 92
all 36512
imp 36513 92
* 0 36510
+ 36515 733
= 20 36516
imp 36517 92
all 36518
imp 36519 92
imp 36520 92
imp 36514 36521
imp 36522 92
imp 36523 92
imp 36508 36524
imp 36525 92
imp 36526 92
imp 823 36527
imp 36528 92
imp 36529 92
all 36530
imp 36531 92
imp 36532 92
all 36533
imp 36534 92
imp 36535 1978
imp 36536 92
imp 36537 92
imp 36501 36538
imp 36539 92
imp 36540 92
all 36541
imp 36542 92
imp 36543 92
all 36544
imp 36545 92
imp 36546 92
all 36547
imp 36548 92
imp 36549 92
all 36550
imp 36551 92
imp 36500 36552
imp 36553 92
imp 36496 36554
imp 36555 92
= 1818 1933
imp 13870 2165
imp 36557 36558
imp 36556 36559
all 36560
all 36561
all 36562
all 36563
all 36564
spec 2174 1208 5550
spec 36565 1063 36566
spec 36490 1056 36567
spec 36448 151 36568
spec 36408 136 36569
spec 36374 20 36570
spec 36341 8 36571
mp 13688 36572 5550
mp 36309 36573 5550
mp 36228 36574 5550
mp 2512 36575 5550
mp 1685 36576 5550
refl 35123
law 36578
subst 36308 18996 136 36577 36579
subst 35126 35127 35124 36306 36580
* 20 35145
* 8 36582
+ 18980 36583
= 0 35125
* 35321 18980
+ 54 1241
* 20 18921
* 36587 36588
= 36589 0
* 54 18980
* 1208 18980
+ 36591 36592
* 54 36588
* 1241 36588
+ 36594 36595
= 36596 0
+ 18980 36592
+ 36588 36595
+ 36588 0
= 36599 36600
= 36595 0
* 1208 18855
* 8 36603
* 1241 18921
* 20 36605
= 36606 73
= 36605 0
* 20 3621
* 136 28332
= 36610 670
= 8060 10514
spec 69 1208 5550
spec 36612 1056 36613
refl 36609
law 36615
subst 36611 3621 35145 36614 36616
* 19323 1056
* 19343 0
* 136 8060
= 36619 36620
spec 12647 1208 12648
spec 36621 1056 36622
* 19180 1056
* 1241 136
* 36625 1063
= 36626 18872
spec 36612 20 36613
refl 36624
law 36629
subst 36627 19180 19323 36628 36630
= 0 36626
* 36625 0
* 1241 670
= 36633 36634
all 10591
spec 89 1208 5550
spec 36636 20 36637
spec 36635 1056 36638
subst 36632 36624 36603 36639 36630
subst 36608 36624 36618 36631 36640
subst 36608 36618 36609 36623 36641
subst 36608 36609 36582 36617 36642
refl 36604
law 36644
subst 36607 36603 36582 36643 36645
* 1429 18855
* 19282 0
* 20 8060
= 36648 36649
spec 12689 1208 12690
spec 36650 18855 36651
* 6698 18855
* 10272 18921
* 0 18921
= 36654 36655
spec 36612 8 36613
refl 36653
law 36658
subst 36656 6698 1429 36657 36659
= 0 36654
* 10272 0
* 1241 73
= 36662 36663
spec 36636 8 36637
spec 36664 18855 36665
subst 36661 36653 36592 36666 36659
subst 36602 36653 36647 36660 36667
subst 36602 36647 36604 36652 36668
subst 36602 36604 36583 36646 36669
refl 36598
law 36671
subst 36601 36592 36583 36670 36672
+ 0 36595
= 36596 36674
spec 59 18980 5550
refl 36593
law 36677
subst 36675 36591 18980 36676 36678
subst 36597 36598 36584 36673 36679
* 36587 0
+ 58 8060
= 36681 36682
spec 12314 1208 12315
spec 36683 18980 36684
subst 36590 36593 36584 36680 36685
* 35321 18996
* 36587 18997
= 36688 36681
= 18997 0
subst 36690 18994 18980 18995 19001
refl 36687
law 36692
subst 36689 18996 18980 36691 36693
* 0 18997
= 35125 36695
= 1828 0
+ 0 1241
= 6426 36698
spec 18 1208 5550
spec 36699 54 36700
= 0 3224
= 3224 0
= 9975 217
add0 1208
law 36705
refl 35346
law 36707
subst 36704 10174 1208 36706 36708
addS 1208 1
law 36710
subst 36703 35346 1623 36709 36711
refl 3184
law 36713
subst 36702 3184 1623 36712 36714
subst 36697 3184 35321 36701 36715
subst 36696 1623 35321 36716 36579
subst 35126 36687 36586 36694 36717
subst 35126 36586 36584 36686 36718
subst 36585 35123 36584 36719 36579
* 35146 12792
* 1063 1241
+ 1063 36722
* 36723 4726
= 36724 0
* 35145 12792
+ 19028 36726
* 36722 4726
+ 19029 36728
= 36729 0
+ 18980 36726
+ 36588 36728
= 36732 36600
= 36728 0
* 8 19323
* 1056 36735
* 20 19343
* 1063 36737
= 36738 0
* 1056 19323
* 8 36740
* 1063 19343
* 20 36742
= 36743 73
= 36742 0
* 18855 1208
spec 18948 1208 18949
* 14899 1208
* 18844 1241
= 36749 10514
refl 36748
law 36751
subst 36750 14899 18855 18875 36752
= 0 36749
* 18844 0
* 1063 670
= 36755 36756
spec 18900 20 18901
spec 36757 1208 36758
subst 36754 36748 36740 36759 36752
subst 36745 36748 36746 36753 36760
subst 36745 36746 36582 36747 36761
refl 36741
law 36763
subst 36744 36740 36582 36762 36764
* 1355 19323
spec 19040 19323 19041
* 17573 19323
* 19008 19343
* 0 19343
= 36769 36770
refl 36768
law 36772
subst 36771 17573 1355 19011 36773
= 0 36769
spec 19052 19323 19053
subst 36775 36768 36736 36776 36773
subst 36739 36768 36766 36774 36777
subst 36739 36766 36741 36767 36778
subst 36739 36741 36583 36765 36779
* 1208 12792
* 1056 36781
* 1241 4726
* 1063 36783
= 36784 7830
= 36783 0
* 8 19180
* 20 36625
= 36788 73
refl 36787
law 36790
subst 36789 19180 19323 36628 36791
* 1429 20
spec 36650 20 36651
* 6698 20
* 10272 136
= 36796 1475
refl 36795
law 36798
subst 36797 6698 1429 36657 36799
= 0 36796
spec 36664 20 36665
subst 36801 36795 36781 36802 36799
subst 36786 36795 36793 36800 36803
subst 36786 36793 36787 36794 36804
subst 36786 36787 36735 36792 36805
refl 36782
law 36807
subst 36785 36781 36735 36806 36808
* 36722 0
* 1063 8060
= 36810 36811
spec 18900 1208 18901
spec 36812 12792 36813
subst 36734 36782 36736 36809 36814
subst 36734 36736 36583 36780 36815
refl 36731
law 36817
subst 36733 36726 36583 36816 36818
+ 0 36728
= 36729 36820
refl 36727
law 36822
subst 36821 19028 18980 19058 36823
subst 36730 36731 36584 36819 36824
* 36723 0
+ 7830 36810
= 36826 36827
* 14198 0
+ 7925 62
= 36829 36830
all 36831
spec 83 1056 5550
spec 36832 35145 36833
spec 36828 12792 36834
subst 36725 36727 36584 36825 36835
* 35146 72
* 36723 640
= 36838 36826
refl 36837
law 36840
subst 36839 72 12792 12806 36841
= 35121 14545
= 35102 0
* 35321 1056
* 36587 1063
= 36846 0
+ 9230 3621
+ 9249 28332
= 36849 0
+ 1056 3621
+ 1063 28332
= 36852 6375
refl 36851
law 36854
subst 36853 3621 35145 36614 36855
+ 0 28332
= 36849 36857
spec 59 1056 5550
refl 36848
law 36860
subst 36858 9230 1056 36859 36861
subst 36850 36851 35146 36856 36862
spec 36683 1056 36684
subst 36847 36848 35146 36863 36864
= 35102 18872
refl 35096
law 36867
subst 36866 1623 35321 36716 36868
subst 36844 36845 35146 36865 36869
* 35096 72
refl 36871
law 36872
subst 36843 35096 35146 36870 36873
subst 35122 36837 36721 36842 36874
subst 35122 36721 36584 36836 36875
subst 35122 36584 35123 36720 36876
subst 35122 35123 35124 36581 36877
subst 35120 72 217 5550 36878
mp 35101 35117 36879
mp 35098 5550 36880
intro 36881
gen 36882
mp 35078 35095 36883
intro 36884
dne 36885
mp 35075 5550 36886
intro 36887
gen 36888
mp 13470 13471 36889
intro 36890
dne 36891
mp 35072 5550 36892
intro 36893
gen 36894
mp 14869 14870 36895
intro 36896
dne 36897
mp 35070 5550 36898
intro 36899
gen 36900
mp 14869 14870 36901
intro 36902
dne 36903
mp 35069 5550 36904
intro 36905
gen 36906
mp 2485 35068 36907
intro 36908
dne 36909
mp 3094 5550 36910
intro 36911
= 742 3166
imp 2845 215
imp 2181 36914
imp 23717 215
= 1818 1241
imp 2946 2455
imp 36918 92
imp 36919 92
imp 36917 36920
imp 36921 92
imp 36922 92
all 36923
imp 36924 92
imp 36925 92
all 36926
imp 36927 92
imp 36928 92
all 36929
imp 36930 92
imp 36931 92
all 36932
imp 36933 92
imp 17887 36934
imp 36935 92
imp 36916 36936
imp 36937 92
imp 36938 215
imp 23717 36939
all 36940
spec 2480 136 5550
spec 36941 20 36942
spec 36915 8 36943
mp 452 36944 5550
mp 2560 36945 5550
subst 580 8 1 36946 11713
* 447 1
= 36948 24237
imp 2368 215
imp 2405 2341
imp 36951 92
imp 36952 92
imp 2370 36953
imp 36954 92
imp 36955 92
all 36956
imp 36957 92
imp 36958 92
all 36959
imp 36960 92
imp 36961 92
all 36962
imp 36963 92
imp 36964 92
all 36965
imp 36966 92
imp 738 36967
imp 36968 92
imp 36950 36969
imp 36970 92
imp 36971 215
imp 2368 36972
imp 23519 215
= 28 1307
imp 36975 92
all 36976
imp 36977 92
= 1818 1828
imp 28683 2455
imp 36980 92
imp 36981 92
imp 36979 36982
imp 36983 92
imp 36984 92
all 36985
imp 36986 92
imp 36987 92
all 36988
imp 36989 92
imp 36990 92
all 36991
imp 36992 92
imp 36993 92
all 36994
imp 36995 92
imp 36978 36996
imp 36997 92
imp 36974 36998
imp 36999 92
imp 37000 215
imp 23519 37001
all 37002
spec 2480 261 5550
spec 37003 192 37004
spec 36973 0 37005
= 2364 9
imp 37007 92
all 37008
imp 37009 92
imp 7578 37010
spec 199 261 5550
spec 37011 20 37012
mp 452 37013 5550
mp 2693 37006 37014
mp 3091 37015 5550
subst 425 0 1 37016 10059
= 36948 0
* 1 192
= 0 35040
= 35040 0
* 1 16196
spec 52 16196 5550
= 35040 51
refl 37019
law 37025
subst 37024 192 16196 24233 37026
subst 37021 37022 1 37023 37027
subst 37020 37019 1 37028 37026
* 12230 1
mul0 12230
law 37031
= 36948 13522
* 261 1
refl 37034
law 37035
subst 37033 261 12230 12279 37036
subst 37018 37030 1 37032 37037
subst 37018 1 37019 37029 37038
subst 36949 1 0 37017 37039
subst 36913 1 8 36947 37040
mp 3094 5550 37041
intro 37042
mp 35063 36912 37043
intro 37044
dne 37045
intro 37046
intro 37047
gen 37048
gen 37049
gen 37050
gen 37051
mp 3100 35062 37052
intro 37053
imp 2486 932
imp 156 215
imp 37056 92
imp 37055 37057
imp 37058 92
imp 37059 92
all 37060
imp 37061 92
spec 37060 0 5550
mp 3060 5550 20098
mp 141 5550 5550
intro 37065
dne 37066
intro 37067
mp 3061 37064 37068
intro 37069
mp 3064 37063 37070
intro 37071
mp 37062 5550 37072
intro 37073
gen 37074
mp 227 19946 37075
intro 37076
dne 37077
mp 3067 5550 37078
intro 37079
= 2 8
imp 228 37081
imp 132 1594
imp 37083 92
imp 37082 37084
imp 37085 92
spec 3065 1 5550
= 16225 0
spec 237 8 20108
mp 228 37089 5550
mp 132 37090 5550
subst 37088 0 8 37091 21998
intro 37092
mp 37082 5550 37093
intro 14056
mp 37083 37094 37095
intro 37096
mp 37086 37087 37097
intro 37098
mp 3067 5550 37099
intro 37100
mp 224 37080 37101
intro 37102
dne 37103
gen 37104
gen 37105
mp 3069 37054 37106
intro 37107
imp 827 2016
= 2018 733
imp 1650 2076
imp 37111 92
imp 37112 92
imp 37110 37113
imp 37114 92
imp 37115 92
all 37116
imp 37117 92
imp 37118 92
all 37119
imp 37120 92
imp 37121 92
all 37122
imp 37123 92
imp 37124 92
all 37125
imp 37126 92
imp 14100 37127
imp 37128 92
imp 37109 37129
imp 37130 92
imp 4235 215
= 2018 1056
imp 1855 3024
imp 37134 92
imp 37135 92
imp 37133 37136
imp 37137 92
imp 37138 92
all 37139
imp 37140 92
imp 37141 92
all 37142
imp 37143 92
imp 37144 92
all 37145
imp 37146 92
imp 37147 92
all 37148
imp 37149 92
imp 11428 37150
imp 37151 92
imp 37132 37152
imp 37153 92
= 8 58
imp 37154 37155
imp 1766 37156
imp 31943 37157
imp 32001 2890
imp 37159 92
imp 37160 92
imp 2067 37161
imp 37162 92
imp 37163 92
all 37164
imp 37165 92
imp 37166 92
all 37167
imp 37168 92
imp 3045 2846
imp 2067 37170
imp 37169 37171
all 37172
= 1882 1
imp 37174 92
all 37175
imp 37176 92
imp 37177 215
= 5 1063
imp 37179 92
all 37180
imp 37181 92
= 2018 1598
imp 1932 3024
imp 37184 92
imp 37185 92
imp 37183 37186
imp 37187 92
imp 37188 92
all 37189
imp 37190 92
imp 37191 92
all 37192
imp 37193 92
imp 37194 92
all 37195
imp 37196 92
imp 37197 92
all 37198
imp 37199 92
imp 37182 37200
imp 37201 92
imp 37178 37202
imp 37203 92
imp 37204 2890
imp 37205 92
imp 37206 92
imp 2067 37207
imp 37208 92
imp 37209 92
all 37210
imp 37211 92
imp 37212 92
all 37213
imp 37214 92
imp 31932 2846
imp 2067 37216
imp 37215 37217
all 37218
all 37219
= 7717 1056
imp 37221 92
all 37222
imp 37223 92
imp 37224 215
= 1889 1208
imp 37226 92
all 37227
imp 37228 92
= 1894 1820
imp 13565 2867
imp 37231 92
imp 37232 92
imp 37230 37233
imp 37234 92
imp 37235 92
all 37236
imp 37237 92
imp 37238 92
all 37239
imp 37240 92
imp 37241 92
all 37242
imp 37243 92
imp 37244 92
all 37245
imp 37246 92
imp 37229 37247
imp 37248 92
imp 37225 37249
imp 37250 92
imp 37251 2890
imp 37252 92
imp 37253 92
imp 1879 37254
imp 37255 92
imp 37256 92
all 37257
imp 37258 92
imp 37259 92
all 37260
imp 37261 92
= 2910 151
imp 37263 92
all 37264
imp 37265 92
imp 37266 215
= 2187 1241
imp 2946 2824
imp 37269 92
imp 37270 92
imp 37268 37271
imp 37272 92
imp 37273 92
all 37274
imp 37275 92
imp 37276 92
all 37277
imp 37278 92
imp 37279 92
all 37280
imp 37281 92
imp 37282 92
all 37283
imp 37284 92
imp 11722 37285
imp 37286 92
imp 37267 37287
imp 37288 92
imp 37289 2846
imp 2820 37290
imp 37262 37291
all 37292
all 37293
all 37294
spec 2908 8 5550
spec 37295 1 37296
spec 37220 0 37297
spec 37173 54 37298
spec 37158 54 37299
mp 3056 37300 5550
mp 1766 37301 5550
spec 2097 8 5550
mp 37131 37302 37303
subst 128 340 54 21841 37304
intro 37305
gen 37306
gen 37307
mp 3059 37108 37308
intro 37309
+ 5181 0
= 37311 20
imp 37312 92
all 37313
imp 37314 92
= 137 5181
imp 37316 92
all 37317
imp 37318 92
= 152 5465
imp 37320 92
all 37321
imp 37322 92
+ 5465 0
= 37324 8
imp 37325 92
all 37326
imp 37327 92
imp 37328 1154
imp 37323 37329
spec 9752 4035 9753
spec 37330 8 37331
= 20 4035
imp 12426 1154
spec 134 20 5550
spec 37334 4035 37335
= 0 5181
refl 4035
law 37338
subst 37337 4035 20 12302 37339
mp 37333 37336 37340
mp 37319 37332 37341
= 16277 20
imp 37343 92
all 37344
imp 37345 92
= 37311 3362
imp 37347 92
all 37348
imp 37349 92
= 37324 4721
imp 37351 92
all 37352
imp 37353 92
= 34881 8
imp 37355 92
all 37356
imp 37357 92
imp 37358 37328
imp 37354 37359
+ 5707 0
= 37361 20
imp 37362 92
all 37363
imp 37364 92
= 37361 8
imp 37366 92
all 37367
imp 37368 92
imp 132 37369
imp 37365 37370
all 37371
spec 149 4035 5550
spec 37372 13524 37373
spec 37360 8 37374
= 37324 72
imp 37376 92
all 37377
imp 37378 92
imp 1154 37379
imp 456 37380
+ 4035 0
= 37382 172
imp 37383 92
all 37384
imp 37385 92
imp 132 37386
imp 635 37387
all 37388
all 37389
spec 181 54 5550
spec 37390 0 37391
spec 37389 20 37392
spec 37381 20 37393
mp 511 37394 35089
mp 5650 37395 9031
mp 37350 37375 37396
= 13524 8
= 3362 0
imp 37399 37358
spec 134 13524 5550
spec 37400 8 37401
imp 2888 3371
imp 37403 92
imp 37404 92
imp 1879 37405
imp 37406 92
imp 37407 92
all 37408
imp 37409 92
imp 37410 92
all 37411
imp 37412 92
imp 31673 2890
imp 37414 92
imp 37415 92
imp 2536 37416
imp 37417 92
imp 37418 92
all 37419
imp 37420 92
imp 37421 92
all 37422
imp 37423 92
imp 2994 2846
imp 1685 37425
imp 37424 37426
imp 31708 33575
imp 37428 92
imp 37429 92
imp 2258 37430
imp 37431 92
imp 37432 92
all 37433
imp 37434 92
imp 37435 92
all 37436
imp 37437 92
imp 2888 3370
imp 1879 37439
imp 37438 37440
all 37441
imp 31673 2846
imp 2536 37443
imp 32975 37444
all 37445
all 37446
imp 15458 215
imp 13870 2867
imp 37449 92
imp 37450 92
imp 15464 37451
imp 37452 92
imp 37453 92
all 37454
imp 37455 92
imp 37456 92
all 37457
imp 37458 92
imp 37459 92
all 37460
imp 37461 92
imp 37462 92
all 37463
imp 37464 92
imp 15463 37465
imp 37466 92
imp 37448 37467
imp 37468 92
imp 37469 2890
imp 37470 92
imp 37471 92
imp 1879 37472
imp 37473 92
imp 37474 92
all 37475
imp 37476 92
imp 37477 92
all 37478
imp 37479 92
imp 32077 2846
imp 2820 37481
imp 37480 37482
all 37483
all 37484
all 37485
spec 2908 151 5550
spec 37486 136 37487
spec 37447 8 37488
spec 37442 0 37489
spec 37427 20 37490
mp 37413 37491 5550
mp 1719 37492 5550
mp 3131 37493 5550
subst 580 8 13524 37494 11713
mp 37398 37402 37495
mp 37346 37397 37496
mp 37315 37342 37497
mp 141 5550 37498
intro 37499
gen 37500
mp 13470 13471 37501
intro 37502
dne 37503
intro 37504
intro 37505
gen 37506
gen 37507
gen 37508
gen 37509
mp 3011 37310 37510
intro 37511
= 67 758
imp 13831 775
imp 1855 37514
imp 13507 128
imp 2258 37516
all 37517
spec 2162 733 5550
spec 37518 8 37519
spec 37515 136 37520
mp 1879 37521 5550
mp 15271 37522 5550
subst 580 8 136 37523 11713
= 4568 758
imp 1886 630
imp 1969 3107
imp 37527 92
imp 37528 92
imp 1932 37529
imp 37530 92
imp 37531 92
imp 1895 37532
imp 37533 92
imp 37534 92
all 37535
imp 37536 92
imp 37537 92
all 37538
imp 37539 92
imp 37540 92
all 37541
imp 37542 92
imp 37543 92
all 37544
imp 37545 92
imp 1893 37546
imp 37547 92
imp 37526 37548
imp 37549 92
imp 31673 128
imp 33574 37551
imp 13631 502
imp 6305 2264
imp 37554 92
imp 37555 92
imp 13658 37556
imp 37557 92
imp 37558 92
imp 13634 37559
imp 37560 92
imp 37561 92
all 37562
imp 37563 92
imp 37564 92
all 37565
imp 37566 92
imp 37567 92
all 37568
imp 37569 92
imp 37570 92
all 37571
imp 37572 92
imp 6383 37573
imp 37574 92
imp 37553 37575
imp 37576 92
imp 31708 128
imp 37577 37578
all 37579
imp 32816 502
imp 13776 2539
imp 37582 92
imp 37583 92
imp 32818 37584
imp 37585 92
imp 37586 92
all 37587
imp 37588 92
imp 37589 92
all 37590
imp 37591 92
imp 37592 92
all 37593
imp 37594 92
imp 37595 92
all 37596
imp 37597 92
imp 21257 37598
imp 37599 92
imp 37581 37600
imp 37601 92
imp 32839 128
imp 37602 37603
all 37604
all 37605
spec 2590 1056 5550
spec 37606 733 37607
spec 37580 0 37608
spec 37552 20 37609
mp 2888 37610 5550
mp 37550 37611 5550
subst 425 0 20 37612 10059
subst 37525 20 0 37613 12670
subst 37513 136 8 37524 37614
subst 22424 62 640 37615 5550
intro 37616
mp 2889 5550 5550
intro 37618
intro 37619
mp 2891 5550 37620
intro 37621
dne 37622
mp 2889 37617 37623
intro 37624
mp 2888 5550 5550
intro 37626
intro 37627
mp 2891 5550 37628
intro 37629
dne 37630
mp 2888 37625 37631
intro 37632
mp 2892 5550 5550
intro 37634
intro 37635
mp 2894 5550 37636
intro 37637
dne 37638
mp 2892 37633 37639
intro 37640
mp 1879 5550 5550
intro 37642
intro 37643
mp 2894 5550 37644
intro 37645
dne 37646
mp 1879 37641 37647
intro 37648
mp 2895 37649 5550
mp 33474 5550 37650
intro 37651
gen 37652
mp 2897 5550 37653
intro 37654
dne 37655
mp 33443 5550 37656
intro 37657
gen 37658
mp 2900 5550 37659
intro 37660
dne 37661
intro 37662
intro 37663
intro 37664
gen 37665
gen 37666
gen 37667
gen 37668
gen 37669
mp 2909 37512 37670
intro 37671
spec 1816 0 5550
imp 3005 92
all 37674
imp 37675 92
imp 2585 92
all 37677
imp 7574 215
= 1818 1208
imp 2223 2455
imp 37681 92
imp 37682 92
imp 37680 37683
imp 37684 92
imp 37685 92
all 37686
imp 37687 92
imp 37688 92
all 37689
imp 37690 92
imp 37691 92
all 37692
imp 37693 92
imp 37694 92
all 37695
imp 37696 92
imp 9348 37697
imp 37698 92
imp 37679 37699
imp 37700 92
imp 37701 92
all 37702
imp 37703 92
spec 2757 20 5550
spec 37704 8 37705
imp 31577 92
= 640 62
imp 37708 92
imp 2994 37709
imp 37710 92
imp 37711 92
imp 1685 37712
imp 37713 92
imp 37714 92
all 37715
imp 37716 92
imp 37717 92
all 37718
imp 37719 92
spec 31576 62 5550
imp 16909 92
imp 2845 37722
imp 37723 92
imp 37724 92
imp 15924 37725
imp 37726 92
imp 37727 92
all 37728
imp 37729 92
spec 37718 8 5550
= 62 62
imp 37732 92
imp 2585 37733
imp 37734 92
imp 37735 92
imp 2158 37736
imp 37737 92
spec 37728 0 5550
mp 2158 5550 5550
mp 2585 5550 5550
mp 37732 37741 16911
intro 37742
mp 37735 37740 37743
intro 37744
mp 37738 37739 37745
intro 37746
mp 37730 37731 37747
intro 37748
mp 37720 37721 37749
intro 37750
mp 37707 5550 37751
intro 37752
gen 37753
mp 37678 37706 37754
intro 37755
dne 37756
mp 37676 5550 37757
intro 37758
gen 37759
mp 1815 37673 37760
intro 37761
dne 37762
gen 37763
gen 37764
mp 2863 37672 37765
intro 37766
= 1622 136
imp 37768 92
all 37769
imp 37770 92
imp 37771 502
= 2487 1208
imp 2223 2539
imp 37774 92
imp 37775 92
imp 37773 37776
imp 37777 92
imp 37778 92
all 37779
imp 37780 92
imp 37781 92
all 37782
imp 37783 92
imp 37784 92
all 37785
imp 37786 92
imp 37787 92
all 37788
imp 37789 92
imp 11718 37790
imp 37791 92
imp 37772 37792
imp 37793 92
imp 37266 630
imp 2946 3110
imp 37796 92
imp 37797 92
imp 37268 37798
imp 37799 92
imp 37800 92
all 37801
imp 37802 92
imp 37803 92
all 37804
imp 37805 92
imp 37806 92
all 37807
imp 37808 92
imp 37809 92
all 37810
imp 37811 92
imp 11722 37812
imp 37813 92
imp 37795 37814
imp 37815 92
= 1882 733
imp 37817 92
all 37818
imp 37819 92
imp 37820 4638
= 2921 1598
imp 1932 31630
imp 37823 92
imp 37824 92
imp 37822 37825
imp 37826 92
imp 37827 92
all 37828
imp 37829 92
imp 37830 92
all 37831
imp 37832 92
imp 37833 92
all 37834
imp 37835 92
imp 37836 92
all 37837
imp 37838 92
imp 11899 37839
imp 37840 92
imp 37821 37841
imp 37842 92
= 15177 20
= 19754 1056
= 19770 1063
= 1880 136
imp 37224 1887
imp 13565 1978
imp 37849 92
imp 37850 92
imp 37230 37851
imp 37852 92
imp 37853 92
all 37854
imp 37855 92
imp 37856 92
all 37857
imp 37858 92
imp 37859 92
all 37860
imp 37861 92
imp 37862 92
all 37863
imp 37864 92
imp 37229 37865
imp 37866 92
imp 37848 37867
imp 37868 92
imp 37847 37869
imp 13831 37870
imp 1879 37871
imp 13620 37872
imp 37846 37873
+ 1056 1063
= 37875 1208
= 7840 1063
imp 37877 92
all 37878
imp 37879 92
imp 37880 13539
= 5412 1941
imp 13658 13574
imp 37883 92
imp 37884 92
imp 37882 37885
imp 37886 92
imp 37887 92
all 37888
imp 37889 92
imp 37890 92
all 37891
imp 37892 92
imp 37893 92
all 37894
imp 37895 92
imp 37896 92
all 37897
imp 37898 92
imp 23711 37899
imp 37900 92
imp 37881 37901
imp 37902 92
imp 15330 37903
imp 13507 37904
imp 2536 37905
imp 13714 37906
imp 37876 37907
all 37908
+ 1063 1208
= 37910 1241
= 7940 1208
imp 37912 92
all 37913
imp 37914 92
imp 37915 13632
= 6228 1598
imp 37917 92
all 37918
imp 37919 92
= 6104 1904
imp 13776 13667
imp 37922 92
imp 37923 92
imp 37921 37924
imp 37925 92
imp 37926 92
all 37927
imp 37928 92
imp 37929 92
all 37930
imp 37931 92
imp 37932 92
all 37933
imp 37934 92
imp 37935 92
all 37936
imp 37937 92
imp 37920 37938
imp 37939 92
imp 37916 37940
imp 37941 92
imp 3103 37942
imp 15122 37943
imp 2258 37944
imp 2946 37945
imp 37911 37946
all 37947
all 37948
= 13839 1241
imp 37950 92
all 37951
imp 37952 92
imp 37953 13750
= 6426 1820
imp 37955 92
all 37956
imp 37957 92
= 6153 1933
imp 13870 13785
imp 37960 92
imp 37961 92
imp 37959 37962
imp 37963 92
imp 37964 92
all 37965
imp 37966 92
imp 37967 92
all 37968
imp 37969 92
imp 37970 92
all 37971
imp 37972 92
imp 37973 92
all 37974
imp 37975 92
imp 37958 37976
imp 37977 92
imp 37954 37978
imp 37979 92
imp 6307 37980
imp 1719 37981
imp 2970 37982
imp 1932 37983
imp 37822 37984
all 37985
all 37986
all 37987
= 13909 1598
imp 37989 92
all 37990
imp 37991 92
imp 37992 1887
= 6591 1941
imp 37994 92
all 37995
imp 37996 92
= 6596 1896
imp 6669 1975
imp 37999 92
imp 38000 92
imp 13939 38001
imp 38002 92
imp 38003 92
imp 37998 38004
imp 38005 92
imp 38006 92
all 38007
imp 38008 92
imp 38009 92
all 38010
imp 38011 92
imp 38012 92
all 38013
imp 38014 92
imp 38015 92
all 38016
imp 38017 92
imp 37997 38018
imp 38019 92
imp 37993 38020
imp 38021 92
imp 1881 38022
imp 1719 38023
imp 1969 38024
imp 13565 38025
imp 37230 38026
all 38027
all 38028
all 38029
all 38030
imp 1881 14027
imp 1719 38032
imp 1879 38033
imp 13658 38034
imp 14028 38035
all 38036
all 38037
all 38038
all 38039
all 38040
spec 2010 1056 5550
spec 38041 151 38042
spec 38031 136 38043
spec 37988 733 38044
spec 37949 20 38045
spec 37909 0 38046
spec 37874 8 38047
= 19770 0
= 0 4963
spec 19334 151 19335
refl 2406
law 38052
subst 38050 2406 19754 38051 38053
subst 38049 2406 1056 5550 38054
mp 37845 38048 38055
mp 1855 38056 5550
mp 13465 38057 5550
mp 1879 38058 5550
= 33792 0
= 2406 1056
imp 1886 4638
imp 1969 6311
imp 38063 92
imp 38064 92
imp 1932 38065
imp 38066 92
imp 38067 92
imp 1895 38068
imp 38069 92
imp 38070 92
all 38071
imp 38072 92
imp 38073 92
all 38074
imp 38075 92
imp 38076 92
all 38077
imp 38078 92
imp 38079 92
all 38080
imp 38081 92
imp 1893 38082
imp 38083 92
imp 38062 38084
imp 38085 92
imp 13538 1887
imp 13104 1975
imp 38088 92
imp 38089 92
imp 13565 38090
imp 38091 92
imp 38092 92
imp 13541 38093
imp 38094 92
imp 38095 92
all 38096
imp 38097 92
imp 38098 92
all 38099
imp 38100 92
imp 38101 92
all 38102
imp 38103 92
imp 38104 92
all 38105
imp 38106 92
imp 6379 38107
imp 38108 92
imp 38087 38109
imp 38110 92
= 4963 1063
imp 13738 15273
imp 1855 38113
imp 13620 38114
imp 38112 38115
imp 38111 38116
imp 13631 13539
imp 6305 13571
imp 38119 92
imp 38120 92
imp 13658 38121
imp 38122 92
imp 38123 92
imp 13634 38124
imp 38125 92
imp 38126 92
all 38127
imp 38128 92
imp 38129 92
all 38130
imp 38131 92
imp 38132 92
all 38133
imp 38134 92
imp 38135 92
all 38136
imp 38137 92
imp 6383 38138
imp 38139 92
imp 38118 38140
imp 38141 92
= 5043 1208
imp 13831 15330
imp 2258 38144
imp 13714 38145
imp 38143 38146
imp 38142 38147
all 38148
imp 13749 13632
imp 6504 13664
imp 38151 92
imp 38152 92
imp 13776 38153
imp 38154 92
imp 38155 92
imp 13752 38156
imp 38157 92
imp 38158 92
all 38159
imp 38160 92
imp 38161 92
all 38162
imp 38163 92
imp 38164 92
all 38165
imp 38166 92
imp 38167 92
all 38168
imp 38169 92
imp 6549 38170
imp 38171 92
imp 38150 38172
imp 38173 92
= 3897 1241
imp 13507 3103
imp 2970 38176
imp 2946 38177
imp 38175 38178
imp 38174 38179
all 38180
all 38181
imp 13843 13750
imp 6669 13782
imp 38184 92
imp 38185 92
imp 13870 38186
imp 38187 92
imp 38188 92
imp 13846 38189
imp 38190 92
imp 38191 92
all 38192
imp 38193 92
imp 38194 92
all 38195
imp 38196 92
imp 38197 92
all 38198
imp 38199 92
imp 38200 92
all 38201
imp 38202 92
imp 6715 38203
imp 38204 92
imp 38183 38205
imp 38206 92
imp 1969 15405
imp 1932 38208
imp 1895 38209
imp 38207 38210
all 38211
all 38212
all 38213
spec 13971 136 14038
spec 38214 151 38215
spec 38182 20 38216
spec 38149 8 38217
spec 38117 0 38218
mp 38086 38219 5550
mp 38061 38220 5550
mp 1855 38221 5550
mp 1879 38222 5550
mp 13465 38223 5550
subst 15185 15154 15158 15183 15181
subst 38060 15158 15154 38225 15178
subst 38060 15154 20 38224 38226
mp 37844 38059 38227
mp 37843 5550 38228
intro 38229
gen 38230
mp 13467 13468 38231
intro 38232
dne 38233
mp 37816 5550 38234
intro 38235
gen 38236
mp 13467 13468 38237
intro 38238
dne 38239
mp 37794 5550 38240
intro 38241
gen 38242
mp 13467 13468 38243
intro 38244
dne 38245
intro 38246
intro 38247
gen 38248
gen 38249
gen 38250
gen 38251
mp 2796 37767 38252
intro 38253
= 393 20
imp 38255 92
all 38256
imp 38257 92
imp 38258 215
= 1818 1307
= 1622 2639
imp 38261 92
all 38262
imp 38263 92
+ 2644 733
= 20 38265
imp 38266 92
all 38267
imp 38268 92
imp 38269 92
imp 38264 38270
imp 38271 92
imp 38272 92
imp 2636 38273
imp 38274 92
imp 38275 92
imp 823 38276
imp 38277 92
imp 38278 92
all 38279
imp 38280 92
imp 38281 92
all 38282
imp 38283 92
imp 38284 2455
imp 38285 92
imp 38286 92
imp 38260 38287
imp 38288 92
imp 38289 92
all 38290
imp 38291 92
imp 38292 92
all 38293
imp 38294 92
imp 38295 92
all 38296
imp 38297 92
imp 38298 92
all 38299
imp 38300 92
imp 17819 38301
imp 38302 92
imp 38259 38303
imp 38304 92
imp 38305 92
all 38306
imp 38307 92
all 38308
imp 2757 38309
all 38310
imp 456 215
= 1818 1
= 1622 810
imp 38314 92
all 38315
imp 38316 92
+ 815 733
= 20 38318
imp 38319 92
all 38320
imp 38321 92
imp 38322 92
imp 38317 38323
imp 38324 92
imp 38325 92
imp 1755 38326
imp 38327 92
imp 38328 92
imp 823 38329
imp 38330 92
imp 38331 92
all 38332
imp 38333 92
imp 38334 92
all 38335
imp 38336 92
imp 38337 2455
imp 38338 92
imp 38339 92
imp 38313 38340
imp 38341 92
imp 38342 92
all 38343
imp 38344 92
imp 38345 92
all 38346
imp 38347 92
imp 38348 92
all 38349
imp 38350 92
imp 38351 92
all 38352
imp 38353 92
imp 9400 38354
imp 38355 92
imp 38312 38356
imp 38357 92
imp 38358 92
all 38359
imp 38360 92
all 38361
ind 2757
imp 511 1594
= 1596 1
imp 38337 1728
imp 38366 92
imp 38367 92
imp 38365 38368
imp 38369 92
imp 38370 92
all 38371
imp 38372 92
imp 38373 92
all 38374
imp 38375 92
imp 38376 92
all 38377
imp 38378 92
imp 38379 92
all 38380
imp 38381 92
imp 4473 38382
imp 38383 92
imp 38364 38384
imp 38385 92
spec 38359 1 5550
imp 511 38386
spec 1751 1 5550
spec 38388 0 38389
mp 511 38390 20139
mp 38386 38387 38391
intro 38392
mp 38361 5550 38393
intro 38394
imp 511 2016
imp 38337 2596
imp 38397 92
imp 38398 92
imp 38365 38399
imp 38400 92
imp 38401 92
all 38402
imp 38403 92
imp 38404 92
all 38405
imp 38406 92
imp 38407 92
all 38408
imp 38409 92
imp 38410 92
all 38411
imp 38412 92
imp 4473 38413
imp 38414 92
imp 38396 38415
imp 38416 92
spec 38359 54 5550
spec 2097 1 5550
subst 38417 1 0 16786 38419
mp 38417 38418 38420
intro 38421
mp 38361 5550 38422
intro 38423
mp 216 38395 38424
intro 38425
dne 38426
gen 38427
mp 38362 38363 38428
spec 222 0 5550
mp 216 38430 5550
imp 3482 215
imp 2723 2564
imp 38433 92
imp 38434 92
imp 3488 38435
imp 38436 92
imp 38437 92
all 38438
imp 38439 92
imp 38440 92
all 38441
imp 38442 92
imp 38443 92
all 38444
imp 38445 92
imp 38446 92
all 38447
imp 38448 92
imp 3487 38449
imp 38450 92
imp 38432 38451
imp 38452 92
imp 38453 92
all 38454
imp 38455 92
imp 2790 92
all 38457
spec 37704 0 5550
imp 28606 215
imp 2405 2824
imp 38461 92
imp 38462 92
imp 28612 38463
imp 38464 92
imp 38465 92
all 38466
imp 38467 92
imp 38468 92
all 38469
imp 38470 92
imp 38471 92
all 38472
imp 38473 92
imp 38474 92
all 38475
imp 38476 92
imp 28611 38477
imp 38478 92
imp 38460 38479
imp 38480 92
imp 38481 92
all 38482
imp 38483 92
= 1622 261
imp 38485 92
all 38486
imp 38487 92
imp 38488 215
= 2628 1208
imp 2223 2667
imp 38491 92
imp 38492 92
imp 38490 38493
imp 38494 92
imp 38495 92
all 38496
imp 38497 92
imp 38498 92
all 38499
imp 38500 92
imp 38501 92
all 38502
imp 38503 92
imp 38504 92
all 38505
imp 38506 92
imp 757 38507
imp 38508 92
imp 38489 38509
imp 38510 92
imp 38511 92
all 38512
imp 36938 92
all 38514
imp 38515 92
spec 38516 9 5550
imp 28653 215
imp 28683 2973
imp 38519 92
imp 38520 92
imp 28659 38521
imp 38522 92
imp 38523 92
all 38524
imp 38525 92
imp 38526 92
all 38527
imp 38528 92
imp 38529 92
all 38530
imp 38531 92
imp 38532 92
all 38533
imp 38534 92
imp 28658 38535
imp 38536 92
imp 38518 38537
imp 38538 92
imp 38539 92
all 38540
imp 38541 92
imp 28606 240
imp 2258 2412
imp 38544 92
imp 38545 92
imp 2405 38546
imp 38547 92
imp 38548 92
imp 28612 38549
imp 38550 92
imp 38551 92
all 38552
imp 38553 92
imp 38554 92
all 38555
imp 38556 92
imp 38557 92
all 38558
imp 38559 92
imp 38560 92
all 38561
imp 38562 92
imp 28611 38563
imp 38564 92
imp 38543 38565
imp 38566 92
spec 38540 11 5550
imp 23523 34778
= 1596 1828
imp 1685 34785
imp 38571 92
imp 38572 92
imp 28683 38573
imp 38574 92
imp 38575 92
imp 38570 38576
imp 38577 92
imp 38578 92
all 38579
imp 38580 92
imp 38581 92
all 38582
imp 38583 92
imp 38584 92
all 38585
imp 38586 92
imp 38587 92
all 38588
imp 38589 92
imp 9696 38590
imp 38591 92
imp 38569 38592
imp 38593 92
subst 9606 136 192 5550 14108
= 2910 447
imp 38596 92
all 38597
imp 38598 92
imp 38599 215
= 2298 1241
imp 2946 2341
imp 38602 92
imp 38603 92
imp 38601 38604
imp 38605 92
imp 38606 92
all 38607
imp 38608 92
imp 38609 92
all 38610
imp 38611 92
imp 38612 92
all 38613
imp 38614 92
imp 38615 92
all 38616
imp 38617 92
imp 11592 38618
imp 38619 92
imp 38600 38620
imp 38621 92
= 23515 447
imp 38623 92
all 38624
imp 38625 92
imp 38626 9397
= 448 1307
imp 38628 92
all 38629
imp 38630 92
= 2298 1828
imp 2334 31259
imp 38633 92
imp 38634 92
imp 28683 38635
imp 38636 92
imp 38637 92
imp 38632 38638
imp 38639 92
imp 38640 92
all 38641
imp 38642 92
imp 38643 92
all 38644
imp 38645 92
imp 38646 92
all 38647
imp 38648 92
imp 38649 92
all 38650
imp 38651 92
imp 38631 38652
imp 38653 92
imp 38627 38654
imp 38655 92
imp 38622 38656
imp 37816 38657
imp 37820 502
imp 1932 27423
imp 38660 92
imp 38661 92
imp 37822 38662
imp 38663 92
imp 38664 92
all 38665
imp 38666 92
imp 38667 92
all 38668
imp 38669 92
imp 38670 92
all 38671
imp 38672 92
imp 38673 92
all 38674
imp 38675 92
imp 11899 38676
imp 38677 92
imp 38659 38678
imp 38679 92
= 1882 734
imp 38681 92
all 38682
imp 38683 92
imp 38684 215
= 25970 1598
imp 1932 26036
imp 38687 92
imp 38688 92
imp 38686 38689
imp 38690 92
imp 38691 92
all 38692
imp 38693 92
imp 38694 92
all 38695
imp 38696 92
imp 38697 92
all 38698
imp 38699 92
imp 38700 92
all 38701
imp 38702 92
imp 11629 38703
imp 38704 92
imp 38685 38705
imp 38706 92
= 28722 734
imp 38708 92
all 38709
imp 38710 92
imp 38711 240
= 1622 1658
imp 38713 92
all 38714
imp 38715 92
= 25970 2231
imp 26033 2412
imp 38718 92
imp 38719 92
imp 28756 38720
imp 38721 92
imp 38722 92
imp 38717 38723
imp 38724 92
imp 38725 92
all 38726
imp 38727 92
imp 38728 92
all 38729
imp 38730 92
imp 38731 92
all 38732
imp 38733 92
imp 38734 92
all 38735
imp 38736 92
imp 38716 38737
imp 38738 92
imp 38712 38739
imp 38740 92
imp 38707 38741
imp 38680 38742
all 38743
spec 31446 20 31447
spec 38744 8 38745
spec 38658 0 38746
mp 37794 38747 5550
mp 38511 38748 5550
subst 38594 192 136 38595 38749
mp 38567 38568 38750
intro 38751
mp 38542 5550 38752
intro 38753
gen 38754
mp 38513 38517 38755
intro 38756
dne 38757
mp 38484 5550 38758
intro 38759
gen 38760
mp 38458 38459 38761
intro 38762
dne 38763
mp 38456 5550 38764
intro 38765
gen 38766
mp 220 38431 38767
intro 38768
dne 38769
mp 38308 5550 38770
intro 38771
+ 831 0
= 38773 8
imp 38774 92
all 38775
imp 38776 92
imp 38777 2016
= 11 192
imp 38779 92
all 38780
imp 38781 92
= 1596 734
imp 20752 1618
all 38784
all 38785
= 1622 20735
imp 38787 92
all 38788
imp 38789 92
+ 20740 733
= 20 38791
imp 38792 92
all 38793
imp 38794 92
imp 38795 92
imp 38790 38796
imp 38797 92
imp 38798 92
imp 38786 38799
imp 38800 92
imp 38801 92
imp 823 38802
imp 38803 92
imp 38804 92
all 38805
imp 38806 92
imp 38807 92
all 38808
imp 38809 92
imp 38810 2596
imp 38811 92
imp 38812 92
imp 38783 38813
imp 38814 92
imp 38815 92
all 38816
imp 38817 92
imp 38818 92
all 38819
imp 38820 92
imp 38821 92
all 38822
imp 38823 92
imp 38824 92
all 38825
imp 38826 92
imp 38782 38827
imp 38828 92
imp 38778 38829
imp 38830 92
spec 38306 54 5550
= 393 8
imp 38833 92
all 38834
imp 38835 92
imp 38836 2016
= 1596 1307
imp 38284 2596
imp 38839 92
imp 38840 92
imp 38838 38841
imp 38842 92
imp 38843 92
all 38844
imp 38845 92
imp 38846 92
all 38847
imp 38848 92
imp 38849 92
all 38850
imp 38851 92
imp 38852 92
all 38853
imp 38854 92
imp 11409 38855
imp 38856 92
imp 38837 38857
imp 38858 92
spec 2097 9 5550
subst 38859 1 0 16786 38860
mp 38831 38832 38861
intro 38862
mp 38308 5550 38863
intro 38864
mp 216 38772 38865
intro 38866
dne 38867
gen 38868
intro 38869
gen 38870
mp 38311 38429 38871
mp 2758 38254 38872
intro 38873
imp 11815 92
imp 12421 92
spec 21260 136 21261
mp 2486 38877 35068
mp 11815 5550 12785
intro 38879
mp 38876 38878 38880
+ 447 8
= 38882 733
imp 38883 34861
+ 734 20
= 38885 1056
imp 38886 31361
all 38887
= 23635 1063
= 29251 1658
imp 38890 92
all 38891
imp 38892 92
imp 38893 240
= 26281 2196
imp 26354 2412
imp 38896 92
imp 38897 92
imp 29285 38898
imp 38899 92
imp 38900 92
imp 38895 38901
imp 38902 92
imp 38903 92
all 38904
imp 38905 92
imp 38906 92
all 38907
imp 38908 92
imp 38909 92
all 38910
imp 38911 92
imp 38912 92
all 38913
imp 38914 92
imp 14481 38915
imp 38916 92
imp 38894 38917
imp 38918 92
imp 33875 38919
imp 33574 38920
imp 38889 38921
all 38922
all 38923
= 2176 1208
imp 32050 502
imp 13658 2267
imp 38927 92
imp 38928 92
imp 32056 38929
imp 38930 92
imp 38931 92
all 38932
imp 38933 92
imp 38934 92
all 38935
imp 38936 92
imp 38937 92
all 38938
imp 38939 92
imp 38940 92
all 38941
imp 38942 92
imp 32055 38943
imp 38944 92
imp 38926 38945
imp 38946 92
= 7840 447
imp 38948 92
all 38949
imp 38950 92
imp 38951 215
= 2298 1941
imp 13658 2341
imp 38954 92
imp 38955 92
imp 38953 38956
imp 38957 92
imp 38958 92
all 38959
imp 38960 92
imp 38961 92
all 38962
imp 38963 92
imp 38964 92
all 38965
imp 38966 92
imp 38967 92
all 38968
imp 38969 92
imp 23458 38970
imp 38971 92
imp 38952 38972
imp 38973 92
imp 29611 240
imp 29375 2415
imp 38976 92
imp 38977 92
imp 29617 38978
imp 38979 92
imp 38980 92
all 38981
imp 38982 92
imp 38983 92
all 38984
imp 38985 92
imp 38986 92
all 38987
imp 38988 92
imp 38989 92
all 38990
imp 38991 92
imp 29616 38992
imp 38993 92
imp 38975 38994
imp 38995 92
imp 38974 38996
imp 38947 38997
imp 38925 38998
all 38999
all 39000
all 39001
spec 2443 151 5550
spec 39002 136 39003
spec 38924 0 39004
spec 38888 20 39005
spec 38884 8 39006
mp 2624 39007 5550
mp 3131 39008 5550
mp 3156 39009 5550
mp 34809 5550 39010
intro 39011
gen 39012
mp 2626 38881 39013
intro 39014
dne 39015
mp 2747 5550 39016
intro 39017
= 0 21
= 16 54
imp 11782 2016
= 2487 1056
imp 2536 2073
imp 39023 92
imp 39024 92
imp 1855 39025
imp 39026 92
imp 39027 92
imp 39022 39028
imp 39029 92
imp 39030 92
all 39031
imp 39032 92
imp 39033 92
all 39034
imp 39035 92
imp 39036 92
all 39037
imp 39038 92
imp 39039 92
all 39040
imp 39041 92
imp 5650 39042
imp 39043 92
imp 39021 39044
imp 39045 92
imp 11782 502
imp 1855 2539
imp 39048 92
imp 39049 92
imp 39022 39050
imp 39051 92
imp 39052 92
all 39053
imp 39054 92
imp 39055 92
all 39056
imp 39057 92
imp 39058 92
all 39059
imp 39060 92
imp 39061 92
all 39062
imp 39063 92
imp 5650 39064
imp 39065 92
imp 39047 39066
imp 39067 92
= 448 151
imp 39069 92
all 39070
imp 39071 92
imp 39072 630
= 2187 1063
imp 2512 3110
imp 39075 92
imp 39076 92
imp 39074 39077
imp 39078 92
imp 39079 92
all 39080
imp 39081 92
imp 39082 92
all 39083
imp 39084 92
imp 39085 92
all 39086
imp 39087 92
imp 39088 92
all 39089
imp 39090 92
imp 9325 39091
imp 39092 92
imp 39073 39093
imp 39094 92
imp 39072 215
imp 2512 2824
imp 39097 92
imp 39098 92
imp 39074 39099
imp 39100 92
imp 39101 92
all 39102
imp 39103 92
imp 39104 92
all 39105
imp 39106 92
imp 39107 92
all 39108
imp 39109 92
imp 39110 92
all 39111
imp 39112 92
imp 9325 39113
imp 39114 92
imp 39096 39115
imp 39116 92
imp 39117 775
imp 39095 39118
= 1622 733
imp 39120 92
all 39121
imp 39122 92
imp 39123 502
= 2921 1208
imp 2223 27423
imp 39126 92
imp 39127 92
imp 39125 39128
imp 39129 92
imp 39130 92
all 39131
imp 39132 92
imp 39133 92
all 39134
imp 39135 92
imp 39136 92
all 39137
imp 39138 92
imp 39139 92
all 39140
imp 39141 92
imp 19909 39142
imp 39143 92
imp 39124 39144
imp 39145 92
imp 39123 215
imp 2223 2973
imp 39148 92
imp 39149 92
imp 39125 39150
imp 39151 92
imp 39152 92
all 39153
imp 39154 92
imp 39155 92
all 39156
imp 39157 92
imp 39158 92
all 39159
imp 39160 92
imp 39161 92
all 39162
imp 39163 92
imp 19909 39164
imp 39165 92
imp 39147 39166
imp 39167 92
imp 39168 128
imp 39146 39169
all 39170
imp 23403 502
= 2487 1241
imp 2946 2539
imp 39174 92
imp 39175 92
imp 39173 39176
imp 39177 92
imp 39178 92
all 39179
imp 39180 92
imp 39181 92
all 39182
imp 39183 92
imp 39184 92
all 39185
imp 39186 92
imp 39187 92
all 39188
imp 39189 92
imp 9715 39190
imp 39191 92
imp 39172 39192
imp 39193 92
imp 23403 215
imp 2946 2564
imp 39196 92
imp 39197 92
imp 39173 39198
imp 39199 92
imp 39200 92
all 39201
imp 39202 92
imp 39203 92
all 39204
imp 39205 92
imp 39206 92
all 39207
imp 39208 92
imp 39209 92
all 39210
imp 39211 92
imp 9715 39212
imp 39213 92
imp 39195 39214
imp 39215 92
imp 39216 128
imp 39194 39217
all 39218
all 39219
spec 2590 20 5550
spec 39220 20 39221
spec 39171 8 39222
spec 39119 54 39223
subst 28822 136 20 5550 5550
mp 39068 39224 39225
spec 2617 20 5550
mp 39046 39226 39227
subst 580 8 54 39228 11713
= 255 54
imp 2362 215
imp 2292 39231
spec 36941 192 36942
spec 39232 0 39233
subst 9606 136 20 5550 14108
spec 110 192 5550
subst 12103 20 136 39235 39236
mp 2622 39234 39237
mp 2688 39238 5550
subst 425 0 1 39239 10059
subst 39230 1 0 39240 21830
subst 39020 54 8 39229 39241
subst 39019 11 54 39242 30249
imp 12103 2016
= 2298 151
imp 2334 2073
imp 39246 92
imp 39247 92
imp 2043 39248
imp 39249 92
imp 39250 92
imp 39245 39251
imp 39252 92
imp 39253 92
all 39254
imp 39255 92
imp 39256 92
all 39257
imp 39258 92
imp 39259 92
all 39260
imp 39261 92
imp 39262 92
all 39263
imp 39264 92
imp 7568 39265
imp 39266 92
imp 39244 39267
imp 39268 92
= 261 217
subst 39270 20 136 39235 22143
spec 2617 192 5550
subst 39269 192 261 39271 39272
subst 36971 54 11 39243 39273
mp 2747 5550 39274
intro 39275
mp 38875 39018 39276
intro 39277
dne 39278
mp 2747 5550 39279
intro 39280
= 16 1
= 5 1
imp 1154 7578
imp 2181 39284
spec 23720 20 23721
spec 39285 192 39286
mp 452 39287 5550
mp 5540 39288 9756
mp 2622 39234 39289
mp 2688 39290 5550
subst 425 0 1 39291 10059
add0 1
law 39293
subst 39283 1 0 39292 39294
subst 39282 1 8 36947 39295
subst 39019 11 1 39296 30249
imp 23492 1594
= 1596 1623
imp 2405 1728
imp 39300 92
imp 39301 92
imp 39299 39302
imp 39303 92
imp 39304 92
all 39305
imp 39306 92
imp 39307 92
all 39308
imp 39309 92
imp 39310 92
all 39311
imp 39312 92
imp 39313 92
all 39314
imp 39315 92
imp 9651 39316
imp 39317 92
imp 39298 39318
imp 39319 92
imp 23492 39320
spec 1751 261 5550
spec 39321 192 39322
mp 2693 39323 37014
subst 36971 1 11 39297 39324
mp 2747 5550 39325
intro 39326
mp 35063 39281 39327
intro 39328
dne 39329
intro 39330
intro 39331
gen 39332
gen 39333
gen 39334
gen 39335
mp 2753 38874 39336
intro 39337
= 193 20
imp 39339 92
all 39340
imp 39341 92
imp 39342 2016
= 1818 733
imp 1879 2073
imp 39345 92
imp 39346 92
imp 1650 39347
imp 39348 92
imp 39349 92
imp 39344 39350
imp 39351 92
imp 39352 92
all 39353
imp 39354 92
imp 39355 92
all 39356
imp 39357 92
imp 39358 92
all 39359
imp 39360 92
imp 39361 92
all 39362
imp 39363 92
imp 11366 39364
imp 39365 92
imp 39343 39366
imp 39367 92
* 55 54
= 39369 0
= 16225 8
= 15958 20
= 2068 8
imp 39373 39046
imp 2109 39374
imp 2158 39375
imp 2158 39376
imp 39372 39377
= 12265 136
imp 39072 2016
imp 2258 2073
imp 39381 92
imp 39382 92
imp 2512 39383
imp 39384 92
imp 39385 92
imp 39074 39386
imp 39387 92
imp 39388 92
all 39389
imp 39390 92
imp 39391 92
all 39392
imp 39393 92
imp 39394 92
all 39395
imp 39396 92
imp 39397 92
all 39398
imp 39399 92
imp 9325 39400
imp 39401 92
imp 39380 39402
imp 39403 92
imp 2069 39404
imp 2109 39405
imp 2820 39406
imp 15924 39407
imp 39379 39408
all 39409
= 11159 151
imp 39123 2016
imp 2970 2073
imp 39413 92
imp 39414 92
imp 2223 39415
imp 39416 92
imp 39417 92
imp 39125 39418
imp 39419 92
imp 39420 92
all 39421
imp 39422 92
imp 39423 92
all 39424
imp 39425 92
imp 39426 92
all 39427
imp 39428 92
imp 39429 92
all 39430
imp 39431 92
imp 19909 39432
imp 39433 92
imp 39412 39434
imp 39435 92
imp 2069 39436
imp 2109 39437
imp 1685 39438
imp 2043 39439
imp 39411 39440
all 39441
all 39442
= 2910 1056
imp 39444 92
all 39445
imp 39446 92
imp 39447 2016
= 1894 1241
imp 1969 2073
imp 39450 92
imp 39451 92
imp 2946 39452
imp 39453 92
imp 39454 92
imp 39449 39455
imp 39456 92
imp 39457 92
all 39458
imp 39459 92
imp 39460 92
all 39461
imp 39462 92
imp 39463 92
all 39464
imp 39465 92
imp 39466 92
all 39467
imp 39468 92
imp 9831 39469
imp 39470 92
imp 39448 39471
imp 39472 92
imp 2069 39473
imp 1719 39474
imp 1879 39475
imp 1650 39476
imp 39344 39477
all 39478
all 39479
all 39480
imp 14921 1887
= 5412 1598
imp 1932 38090
imp 39484 92
imp 39485 92
imp 39483 39486
imp 39487 92
imp 39488 92
all 39489
imp 39490 92
imp 39491 92
all 39492
imp 39493 92
imp 39494 92
all 39495
imp 39496 92
imp 39497 92
all 39498
imp 39499 92
imp 9835 39500
imp 39501 92
imp 39482 39502
imp 39503 92
imp 1881 39504
imp 1719 39505
imp 2536 39506
imp 1855 39507
imp 39022 39508
all 39509
all 39510
all 39511
all 39512
imp 1881 37869
imp 1719 39514
imp 1879 39515
imp 2512 39516
imp 2769 39517
all 39518
all 39519
all 39520
all 39521
all 39522
spec 2010 8 5550
spec 39523 8 39524
spec 39513 54 39525
spec 39481 1 39526
spec 39443 0 39527
spec 39410 0 39528
spec 39378 54 39529
mp 39371 39530 16230
mp 1780 39531 5550
mp 1780 39532 5550
mp 1766 39533 5550
* 3394 54
= 39535 0
= 39535 55
refl 39369
law 39538
subst 39537 55 0 10692 39539
subst 39536 55 0 10692 39540
mp 39370 39534 39541
mp 39368 5550 39542
intro 39543
gen 39544
mp 1815 37673 39545
intro 39546
dne 39547
gen 39548
mp 2618 39338 39549
intro 39550
= 151 136
= 733 151
= 1056 733
* 1056 217
= 39555 12766
* 1063 217
= 39557 39555
= 1063 1056
imp 39558 39559
* 1208 217
= 39561 245
= 1208 8
imp 39562 39563
all 39564
spec 253 1056 5550
spec 39565 733 39566
spec 39560 0 39567
= 7830 7703
* 640 1056
= 39570 0
* 1056 640
= 0 39572
= 39572 0
= 39572 7703
refl 20272
law 39576
subst 39575 72 12792 12806 39577
subst 39574 35149 35136 35296 39578
subst 39573 20272 35136 39579 39577
= 39570 18879
refl 13533
law 39582
subst 39581 72 12792 12806 39583
subst 39571 35375 35136 35419 39584
subst 39571 35136 20272 39580 39585
= 0 39570
* 670 1056
= 39588 151
imp 13738 39589
imp 36228 39590
imp 36334 39591
imp 36310 39592
imp 38174 39593
= 6306 733
imp 13831 39595
imp 1969 39596
imp 36367 39597
imp 36343 39598
imp 38207 39599
all 39600
imp 13913 13844
imp 6830 13876
imp 39603 92
imp 39604 92
imp 13939 39605
imp 39606 92
imp 39607 92
imp 13915 39608
imp 39609 92
imp 39610 92
all 39611
imp 39612 92
imp 39613 92
all 39614
imp 39615 92
imp 39616 92
all 39617
imp 39618 92
imp 39619 92
all 39620
imp 39621 92
imp 6872 39622
imp 39623 92
imp 39602 39624
imp 39625 92
imp 13104 35824
imp 13565 39627
imp 36401 39628
imp 39626 39629
all 39630
all 39631
imp 33620 35836
imp 6979 35908
imp 39634 92
imp 39635 92
imp 14006 39636
imp 39637 92
imp 39638 92
imp 33626 39639
imp 39640 92
imp 39641 92
all 39642
imp 39643 92
imp 39644 92
all 39645
imp 39646 92
imp 39647 92
all 39648
imp 39649 92
imp 39650 92
all 39651
imp 39652 92
imp 33625 39653
imp 39654 92
imp 39633 39655
imp 39656 92
imp 6305 35933
imp 13658 39658
imp 13634 39659
imp 39657 39660
all 39661
all 39662
all 39663
spec 36490 733 36567
spec 39664 151 39665
spec 39632 136 39666
spec 39601 20 39667
spec 39594 8 39668
mp 38142 39669 5550
mp 36309 39670 5550
mp 36228 39671 5550
mp 2512 39672 5550
mp 1685 39673 5550
subst 39587 13533 136 39674 39583
subst 10324 13533 20272 39586 39675
subst 36690 136 20272 39676 36577
subst 19002 18996 18980 36691 19000
subst 19027 18980 18996 39678 19063
subst 19027 18996 20272 39677 39679
subst 39569 72 217 5550 39680
mp 39556 39568 39681
mp 39554 5550 39682
intro 39683
gen 39684
mp 35078 35095 39685
intro 39686
dne 39687
mp 39553 5550 39688
intro 39689
gen 39690
mp 13470 13471 39691
intro 39692
dne 39693
mp 39552 5550 39694
intro 39695
gen 39696
mp 14869 14870 39697
intro 39698
dne 39699
mp 11815 5550 39700
intro 39701
gen 39702
mp 14869 14870 39703
intro 39704
dne 39705
mp 40 5550 39706
intro 39707
gen 39708
mp 2485 35068 39709
intro 39710
dne 39711
mp 128 5550 39712
intro 39713
spec 36915 0 36943
mp 452 39715 5550
mp 2585 39716 5550
subst 425 0 1 39717 10059
subst 775 1 0 39718 36946
mp 128 5550 39719
intro 39720
mp 35063 39714 39721
intro 39722
dne 39723
intro 39724
intro 39725
gen 39726
gen 39727
gen 39728
gen 39729
mp 2591 39551 39730
intro 39731
mp 2452 5550 5550
intro 39733
intro 39734
mp 2475 5550 39735
intro 39736
dne 39737
mp 2451 39738 5550
intro 39739
intro 39740
gen 39741
gen 39742
gen 39743
mp 2481 39732 39744
intro 39745
imp 2122 511
all 39747
imp 2446 39748
all 39749
imp 2109 511
all 39751
ind 2446
subst 425 0 54 16559 10059
subst 511 54 0 39754 12914
intro 39755
gen 39756
mp 39752 39753 39757
subst 580 8 2137 5550 11713
= 255 739
imp 39760 92
all 39761
imp 39762 92
imp 511 39763
imp 23454 39764
spec 870 192 5550
spec 39765 0 39766
mp 12982 39767 12992
imp 1719 511
spec 39769 0 5550
mp 2136 39770 5550
mp 511 39768 39771
subst 511 2137 8 39759 39772
intro 39773
mp 2138 39774 16700
intro 39775
mp 2136 39776 16708
intro 39777
mp 2141 39778 5550
mp 456 5550 39779
intro 39780
gen 39781
mp 2143 16592 39782
intro 39783
dne 39784
intro 39785
gen 39786
intro 39787
gen 39788
mp 39750 39758 39789
mp 2447 39746 39790
intro 39791
imp 31063 34778
imp 26033 34785
imp 39794 92
imp 39795 92
imp 28683 39796
imp 39797 92
imp 39798 92
imp 31069 39799
imp 39800 92
imp 39801 92
all 39802
imp 39803 92
imp 39804 92
all 39805
imp 39806 92
imp 39807 92
all 39808
imp 39809 92
imp 39810 92
all 39811
imp 39812 92
imp 31068 39813
imp 39814 92
imp 39793 39815
imp 39816 92
= 4364 1
imp 31121 39818
* 62 5043
= 39820 20
imp 39821 92
imp 1719 39822
imp 39823 92
imp 39824 92
imp 26201 39825
imp 39826 92
imp 39827 92
imp 28756 39828
imp 39829 92
imp 39830 92
imp 31123 39831
imp 39832 92
imp 39833 92
all 39834
imp 39835 92
imp 39836 92
all 39837
imp 39838 92
imp 39839 92
all 39840
imp 39841 92
imp 39842 92
all 39843
imp 39844 92
imp 14477 39845
imp 39846 92
imp 39819 39847
imp 39848 92
imp 38893 38365
* 62 3897
= 39851 20
imp 39852 92
imp 1719 39853
imp 39854 92
imp 39855 92
imp 26354 39856
imp 39857 92
imp 39858 92
imp 29285 39859
imp 39860 92
imp 39861 92
imp 38895 39862
imp 39863 92
imp 39864 92
all 39865
imp 39866 92
imp 39867 92
all 39868
imp 39869 92
imp 39870 92
all 39871
imp 39872 92
imp 39873 92
all 39874
imp 39875 92
imp 14481 39876
imp 39877 92
imp 39850 39878
imp 39879 92
* 1693 12220
* 39881 1596
= 39882 35130
s 35127
+ 39884 0
= 39885 20735
imp 39886 92
all 39887
imp 39888 92
+ 20740 35127
= 20 39890
imp 39891 92
all 39892
imp 39893 92
imp 39894 92
imp 39889 39895
imp 39896 92
imp 39897 92
imp 38786 39898
imp 39899 92
imp 39900 92
imp 823 39901
imp 39902 92
imp 39903 92
all 39904
imp 39905 92
imp 39906 92
all 39907
imp 39908 92
s 35128
+ 39910 0
= 39911 2639
imp 39912 92
all 39913
imp 39914 92
+ 2644 35128
= 20 39916
imp 39917 92
all 39918
imp 39919 92
imp 39920 92
imp 39915 39921
imp 39922 92
imp 39923 92
imp 2636 39924
imp 39925 92
imp 39926 92
imp 823 39927
imp 39928 92
imp 39929 92
all 39930
imp 39931 92
imp 39932 92
all 39933
imp 39934 92
+ 1307 734
= 39936 1658
+ 1658 1307
= 39938 1623
imp 2636 33086
imp 39940 92
imp 39941 92
imp 823 39942
imp 39943 92
imp 39944 92
all 39945
imp 39946 92
imp 39947 92
all 39948
imp 39949 92
* 35130 0
* 39951 2406
= 39952 35127
= 2406 1
imp 35591 39954
* 62 4972
= 39956 20
imp 39957 92
imp 1719 39958
imp 39959 92
imp 39960 92
imp 26511 39961
imp 39962 92
imp 39963 92
imp 29375 39964
imp 39965 92
imp 39966 92
imp 35597 39967
imp 39968 92
imp 39969 92
all 39970
imp 39971 92
imp 39972 92
all 39973
imp 39974 92
imp 39975 92
all 39976
imp 39977 92
imp 39978 92
all 39979
imp 39980 92
imp 35596 39981
imp 39982 92
imp 39955 39983
imp 39984 92
imp 39953 39985
imp 39950 39986
imp 35558 39987
imp 35585 39988
imp 39939 39989
+ 1623 1658
= 39991 1828
imp 2306 33127
imp 39993 92
imp 39994 92
imp 823 39995
imp 39996 92
imp 39997 92
all 39998
imp 39999 92
imp 40000 92
all 40001
imp 40002 92
= 34780 35128
= 4963 1
imp 35625 40005
* 62 6393
= 40007 20
imp 40008 92
imp 1719 40009
imp 40010 92
imp 40011 92
imp 26666 40012
imp 40013 92
imp 40014 92
imp 29758 40015
imp 40016 92
imp 40017 92
imp 35631 40018
imp 40019 92
imp 40020 92
all 40021
imp 40022 92
imp 40023 92
all 40024
imp 40025 92
imp 40026 92
all 40027
imp 40028 92
imp 40029 92
all 40030
imp 40031 92
imp 35630 40032
imp 40033 92
imp 40006 40034
imp 40035 92
imp 40004 40036
imp 40003 40037
imp 26033 40038
imp 35684 40039
imp 39992 40040
all 40041
+ 1828 1623
= 40043 2231
= 545 2380
imp 40045 92
all 40046
imp 40047 92
+ 2385 136
= 20 40049
imp 40050 92
all 40051
imp 40052 92
imp 40053 92
imp 40048 40054
imp 40055 92
imp 40056 92
imp 2377 40057
imp 40058 92
imp 40059 92
imp 823 40060
imp 40061 92
imp 40062 92
all 40063
imp 40064 92
imp 40065 92
all 40066
imp 40067 92
= 5043 1
imp 35696 40069
* 62 3907
= 40071 20
imp 40072 92
imp 1719 40073
imp 40074 92
imp 40075 92
imp 34065 40076
imp 40077 92
imp 40078 92
imp 29932 40079
imp 40080 92
imp 40081 92
imp 35702 40082
imp 40083 92
imp 40084 92
all 40085
imp 40086 92
imp 40087 92
all 40088
imp 40089 92
imp 40090 92
all 40091
imp 40092 92
imp 40093 92
all 40094
imp 40095 92
imp 35701 40096
imp 40097 92
imp 40070 40098
imp 40099 92
imp 39821 40100
imp 40068 40101
imp 26201 40102
imp 28756 40103
imp 40044 40104
all 40105
all 40106
= 3897 1
imp 35766 40108
* 62 5086
= 40110 20
imp 40111 92
imp 1719 40112
imp 40113 92
imp 40114 92
imp 35797 40115
imp 40116 92
imp 40117 92
imp 30104 40118
imp 40119 92
imp 40120 92
imp 35773 40121
imp 40122 92
imp 40123 92
all 40124
imp 40125 92
imp 40126 92
all 40127
imp 40128 92
imp 40129 92
all 40130
imp 40131 92
imp 40132 92
all 40133
imp 40134 92
imp 35771 40135
imp 40136 92
imp 40109 40137
imp 40138 92
imp 39852 40139
imp 1719 40140
imp 26354 40141
imp 29285 40142
imp 38895 40143
all 40144
all 40145
all 40146
imp 35835 1887
imp 35902 1975
imp 40149 92
imp 40150 92
imp 35878 40151
imp 40152 92
imp 40153 92
imp 35843 40154
imp 40155 92
imp 40156 92
all 40157
imp 40158 92
imp 40159 92
all 40160
imp 40161 92
imp 40162 92
all 40163
imp 40164 92
imp 40165 92
all 40166
imp 40167 92
imp 35841 40168
imp 40169 92
imp 40148 40170
imp 40171 92
imp 1881 40172
imp 1719 40173
imp 26511 40174
imp 29375 40175
imp 35597 40176
all 40177
all 40178
all 40179
all 40180
= 1818 1905
= 35941 1056
imp 40183 92
all 40184
imp 40185 92
imp 40186 1887
= 1889 6278
imp 40188 92
all 40189
imp 40190 92
= 1894 6803
imp 35987 1978
imp 40193 92
imp 40194 92
imp 40192 40195
imp 40196 92
imp 40197 92
all 40198
imp 40199 92
imp 40200 92
all 40201
imp 40202 92
imp 40203 92
all 40204
imp 40205 92
imp 40206 92
all 40207
imp 40208 92
imp 40191 40209
imp 40210 92
imp 40187 40211
imp 40212 92
imp 1881 40213
imp 1719 40214
imp 1879 40215
imp 29758 40216
imp 40182 40217
all 40218
all 40219
all 40220
all 40221
all 40222
spec 2010 1658 5550
spec 40223 1307 40224
spec 40181 1596 40225
spec 40147 734 40226
spec 40107 35130 40227
spec 40042 1693 40228
spec 39990 12220 40229
= 39938 0
+ 1307 733
s 40232
+ 1658 1056
s 40234
= 40235 217
refl 40233
law 40237
subst 40236 40232 1063 5550 40238
+ 54 19770
+ 54 40240
= 0 40235
= 40235 0
+ 40240 54
+ 54 37875
+ 40245 54
= 40246 0
+ 19770 54
+ 54 40248
+ 37875 54
+ 54 40250
= 40251 255
= 40250 0
+ 733 34204
+ 1056 255
+ 54 1889
= 40255 40256
+ 1063 11
+ 8 6375
= 40258 40259
all 40260
spec 37 733 5550
spec 40261 54 40262
spec 40257 1056 40263
+ 733 3213
+ 1056 3558
= 40266 1889
refl 40265
law 40268
subst 40267 3213 34204 34206 40269
+ 37875 0
+ 1056 6375
= 40271 40272
+ 13420 0
= 40274 40258
all 40275
spec 26 733 5550
spec 40276 1056 40277
spec 40273 54 40278
subst 40253 40265 40254 40270 40279
subst 40253 40254 40240 40264 40280
refl 40249
law 40282
subst 40252 40248 40240 40281 40283
+ 40245 0
+ 54 40271
= 40285 40286
spec 21982 19770 21983
spec 40287 54 40288
subst 40247 40249 40241 40284 40289
s 40240
= 0 40246
+ 40240 1
s 40293
+ 40245 1
s 40295
= 40296 217
add0 40240
law 40298
refl 40294
law 40300
subst 40297 40293 40240 40299 40301
addS 40240 1
law 40303
subst 40247 40294 40291 40302 40304
refl 40244
law 40306
subst 40292 40244 40291 40305 40307
= 40234 0
+ 34204 733
+ 34263 1056
= 40311 0
+ 54 4963
+ 54 5043
= 40314 255
spec 19463 733 19464
refl 40313
law 40317
subst 40315 4963 19770 40316 40318
+ 34263 0
+ 54 6375
= 40320 40321
spec 21982 1056 21983
spec 40322 733 40323
subst 40312 40313 40240 40319 40324
= 40234 19333
refl 40232
law 40327
subst 40326 1307 34204 34221 40328
subst 40309 40310 40240 40325 40329
subst 40236 40232 40240 40330 40238
subst 40243 40291 40244 40308 40331
subst 40243 40244 40241 40290 40332
subst 40242 40233 40241 40333 40238
+ 34204 11130
+ 34263 34204
= 40336 0
+ 1056 11130
+ 54 40338
+ 1063 34204
+ 54 40340
= 40341 255
= 40340 0
+ 1063 255
= 40344 40321
spec 19518 54 19519
spec 40345 733 40346
subst 40343 40313 40240 40319 40347
refl 40339
law 40349
subst 40342 40338 40240 40348 40350
spec 40322 11130 40323
subst 40337 40339 40241 40351 40352
+ 34204 734
+ 34263 1307
= 40355 40320
refl 40354
law 40357
subst 40356 734 11130 32870 40358
+ 0 1307
= 39938 40360
refl 39936
law 40362
subst 40361 1307 34204 34221 40363
subst 40231 40354 40335 40359 40364
subst 40231 40335 40241 40353 40365
subst 40231 40241 40233 40334 40366
subst 40231 40233 1658 40239 40367
mp 39937 40230 40368
mp 35558 40369 36302
spec 34577 8 34578
mp 2536 40371 5550
mp 39935 40370 40372
* 1828 136
s 40374
+ 40375 0
= 40376 2639
imp 40377 92
all 40378
imp 40379 92
+ 2644 40374
= 20 40381
imp 40382 92
all 40383
imp 40384 92
imp 40385 92
imp 40380 40386
imp 40387 92
imp 40388 92
imp 2636 40389
imp 40390 92
imp 40391 92
imp 823 40392
imp 40393 92
imp 40394 92
all 40395
imp 40396 92
imp 40397 92
all 40398
imp 40399 92
imp 13831 40400
spec 1812 733 5550
spec 40401 0 40402
mp 13738 40403 5550
mp 39909 40373 40404
* 35130 1693
* 40406 2406
= 40407 0
* 8 12220
* 40409 151
* 1307 40410
* 1693 0
* 40412 136
* 734 40413
+ 40411 40414
* 20 1693
* 40416 733
* 1658 40417
* 35131 151
* 1307 40419
+ 40418 40420
= 40421 0
+ 5393 16633
* 1307 136
+ 9851 40424
= 40425 34634
= 0 40234
subst 40427 40232 1063 5550 40328
refl 1063
law 40429
subst 14813 1063 40232 40428 40430
= 40425 0
+ 4716 18855
+ 20 40433
+ 20 40434
* 40233 20
* 40235 136
= 0 40437
= 40437 0
* 40241 20
+ 54 40245
* 40441 136
= 40442 0
* 40240 20
+ 4035 40444
* 40245 136
+ 5181 40446
= 40447 0
+ 20 40444
+ 136 40446
= 40450 137
= 40446 0
* 19770 20
+ 4035 40453
* 37875 136
+ 5181 40455
= 40456 0
+ 20 40453
+ 136 40455
= 40459 137
= 40455 0
+ 6362 14899
+ 6391 18844
= 40463 0
+ 4716 14899
+ 17414 18844
+ 17414 0
= 40466 40467
refl 40465
law 40469
subst 40468 14899 18855 18875 40470
= 40463 34323
refl 40462
law 40473
subst 40472 6362 4716 35184 40474
subst 40464 40465 40433 40471 40475
* 37875 0
+ 7703 7830
= 40477 40478
spec 35307 1056 35308
spec 40479 20 40480
subst 40461 40462 40433 40476 40481
refl 40458
law 40483
subst 40460 40453 40433 40482 40484
+ 0 40455
= 40456 40486
refl 40454
law 40488
subst 40487 4035 20 12302 40489
subst 40457 40458 40434 40485 40490
* 40245 0
+ 58 40477
= 40492 40493
spec 12314 19770 12315
spec 40494 20 40495
subst 40452 40454 40434 40491 40496
refl 40449
law 40498
subst 40451 40444 40434 40497 40499
+ 0 40446
= 40447 40501
refl 40445
law 40503
subst 40502 4035 20 12302 40504
subst 40448 40449 40435 40500 40505
* 40441 0
+ 58 40492
= 40507 40508
spec 12314 40240 12315
spec 40509 20 40510
subst 40443 40445 40435 40506 40511
= 40437 1475
refl 40436
law 40514
subst 40513 40233 40241 40333 40515
subst 40439 40440 40435 40512 40516
subst 40438 40436 40435 40517 40515
+ 20 4716
+ 34283 40519
+ 136 17414
+ 34285 40521
= 40522 0
+ 18855 40519
+ 20 40524
+ 18921 40521
+ 136 40526
= 40527 137
= 40526 0
+ 18855 4716
+ 20 40530
+ 18921 17414
+ 136 40532
= 40533 137
+ 18921 0
+ 0 18921
= 40535 40536
spec 18 18855 5550
spec 40537 4716 40538
refl 40531
law 40540
subst 40534 40530 40433 40539 40541
+ 18921 137
+ 136 40535
= 40543 40544
+ 19438 11
+ 8 19445
= 40546 40547
all 40548
spec 37 18855 5550
spec 40549 20 40550
spec 40545 4716 40551
subst 40529 40531 40434 40542 40552
refl 40525
law 40554
subst 40528 40524 40434 40553 40555
+ 34285 0
= 40557 40544
spec 16342 18855 16343
spec 40558 40519 40559
subst 40523 40525 40435 40556 40560
+ 34283 16633
+ 34285 40424
= 40563 40557
= 40424 0
* 11130 20
* 34204 136
= 40567 0
+ 4035 6362
+ 5181 6391
= 40570 0
+ 20 6362
+ 136 6391
= 40573 137
refl 40572
law 40575
subst 40574 6362 4716 35184 40576
+ 0 6391
= 40570 40578
refl 40569
law 40580
subst 40579 4035 20 12302 40581
subst 40571 40572 40519 40577 40582
* 34204 0
+ 58 7703
= 40584 40585
spec 12314 733 12315
spec 40586 20 40587
subst 40568 40569 40519 40583 40588
= 40424 1475
refl 16633
law 40591
subst 40590 734 11130 32870 40592
subst 40565 40566 40519 40589 40593
refl 40562
law 40595
subst 40564 16633 40519 40594 40596
+ 0 40424
= 40425 40598
refl 40423
law 40600
subst 40599 5393 34283 34339 40601
subst 40432 40562 40520 40597 40602
subst 40432 40520 40435 40561 40603
subst 40432 40435 40436 40518 40604
subst 40426 40232 1063 40431 40605
* 1658 0
+ 40607 40420
= 40608 40425
= 0 40417
+ 1056 734
= 40611 1063
+ 1063 1307
= 40613 1208
imp 39950 13622
imp 2512 40615
imp 36228 40616
imp 40614 40617
imp 38142 40618
+ 1208 1658
= 40620 1241
imp 40003 13739
imp 2970 40622
imp 36334 40623
imp 40621 40624
imp 38174 40625
all 40626
+ 1241 1623
= 40628 1598
imp 40068 6307
imp 1969 40630
imp 1932 40631
imp 40629 40632
imp 38207 40633
all 40634
all 40635
imp 13104 13901
imp 13565 40637
imp 13541 40638
imp 39626 40639
all 40640
all 40641
all 40642
imp 33620 1887
imp 14006 15425
imp 40645 92
imp 40646 92
imp 33626 40647
imp 40648 92
imp 40649 92
all 40650
imp 40651 92
imp 40652 92
all 40653
imp 40654 92
imp 40655 92
all 40656
imp 40657 92
imp 40658 92
all 40659
imp 40660 92
imp 33625 40661
imp 40662 92
imp 40644 40663
imp 40664 92
imp 13658 15447
imp 13634 40666
imp 40665 40667
all 40668
all 40669
all 40670
all 40671
imp 33668 1887
imp 33708 1978
imp 40674 92
imp 40675 92
imp 33674 40676
imp 40677 92
imp 40678 92
all 40679
imp 40680 92
imp 40681 92
all 40682
imp 40683 92
imp 40684 92
all 40685
imp 40686 92
imp 40687 92
all 40688
imp 40689 92
imp 33673 40690
imp 40691 92
imp 40673 40692
imp 40693 92
= 1818 1904
imp 13776 2165
imp 40695 40696
imp 40694 40697
all 40698
all 40699
all 40700
all 40701
all 40702
spec 2174 1063 5550
spec 40703 1056 40704
spec 40672 151 40705
spec 40643 734 40706
spec 40636 20 40707
spec 40627 8 40708
spec 40619 12220 40709
mp 38111 40710 5550
= 40613 0
subst 40427 40232 40240 40330 40328
= 40613 6375
refl 40611
law 40715
subst 40714 734 11130 32870 40716
subst 40712 40338 40240 40348 40717
subst 40712 40240 40232 40713 40718
subst 40712 40232 1063 5550 40719
mp 40612 40711 40720
mp 2512 40721 5550
mp 2536 40722 5550
mp 39909 40723 40404
refl 40410
law 40725
subst 40610 40410 20 40724 40726
* 1307 0
+ 9851 40728
= 40729 40425
= 0 40419
= 40232 1063
imp 33848 4638
imp 26354 6311
imp 40734 92
imp 40735 92
imp 13565 40736
imp 40737 92
imp 40738 92
imp 33854 40739
imp 40740 92
imp 40741 92
all 40742
imp 40743 92
imp 40744 92
all 40745
imp 40746 92
imp 40747 92
all 40748
imp 40749 92
imp 40750 92
all 40751
imp 40752 92
imp 33853 40753
imp 40754 92
imp 40733 40755
imp 40756 92
imp 33904 1887
imp 26511 1975
imp 40759 92
imp 40760 92
imp 13658 40761
imp 40762 92
imp 40763 92
imp 33906 40764
imp 40765 92
imp 40766 92
all 40767
imp 40768 92
imp 40769 92
all 40770
imp 40771 92
imp 40772 92
all 40773
imp 40774 92
imp 40775 92
all 40776
imp 40777 92
imp 15077 40778
imp 40779 92
imp 40758 40780
imp 40781 92
= 40234 1208
* 39951 151
= 40784 136
imp 13831 40785
imp 35558 40786
imp 36228 40787
imp 40783 40788
imp 40782 40789
imp 33968 13539
imp 26666 13571
imp 40792 92
imp 40793 92
imp 13776 40794
imp 40795 92
imp 40796 92
imp 33970 40797
imp 40798 92
imp 40799 92
all 40800
imp 40801 92
imp 40802 92
all 40803
imp 40804 92
imp 40805 92
all 40806
imp 40807 92
imp 40808 92
all 40809
imp 40810 92
imp 15081 40811
imp 40812 92
imp 40791 40813
imp 40814 92
+ 1623 1063
= 40816 1241
imp 26033 15331
imp 36334 40818
imp 40817 40819
imp 40815 40820
all 40821
imp 34034 13632
imp 34065 13664
imp 40824 92
imp 40825 92
imp 13870 40826
imp 40827 92
imp 40828 92
imp 34041 40829
imp 40830 92
imp 40831 92
all 40832
imp 40833 92
imp 40834 92
all 40835
imp 40836 92
imp 40837 92
all 40838
imp 40839 92
imp 40840 92
all 40841
imp 40842 92
imp 34039 40843
imp 40844 92
imp 40823 40845
imp 40846 92
+ 1828 1208
= 40848 1598
imp 26201 15364
imp 1932 40850
imp 40849 40851
imp 40847 40852
all 40853
all 40854
= 13909 2196
imp 40856 92
all 40857
imp 40858 92
imp 40859 13750
= 13839 1941
imp 40861 92
all 40862
imp 40863 92
= 35772 1896
imp 35797 13782
imp 40866 92
imp 40867 92
imp 13939 40868
imp 40869 92
imp 40870 92
imp 40865 40871
imp 40872 92
imp 40873 92
all 40874
imp 40875 92
imp 40876 92
all 40877
imp 40878 92
imp 40879 92
all 40880
imp 40881 92
imp 40882 92
all 40883
imp 40884 92
imp 40864 40885
imp 40886 92
imp 40860 40887
imp 40888 92
imp 26354 15405
imp 13565 40890
imp 33854 40891
imp 40889 40892
all 40893
all 40894
all 40895
= 13972 1942
imp 40897 92
all 40898
imp 40899 92
imp 40900 1887
= 13909 1904
imp 40902 92
all 40903
imp 40904 92
= 35842 6234
imp 14006 40151
imp 40907 92
imp 40908 92
imp 40906 40909
imp 40910 92
imp 40911 92
all 40912
imp 40913 92
imp 40914 92
all 40915
imp 40916 92
imp 40917 92
all 40918
imp 40919 92
imp 40920 92
all 40921
imp 40922 92
imp 40905 40923
imp 40924 92
imp 40901 40925
imp 40926 92
imp 26511 2164
imp 13658 40928
imp 33906 40929
imp 40927 40930
all 40931
all 40932
all 40933
all 40934
spec 40703 1307 40704
spec 40935 136 40936
spec 40896 733 40937
spec 40855 20 40938
spec 40822 1693 40939
spec 40790 0 40940
mp 40757 40941 5550
mp 40732 40942 5550
mp 2512 40943 5550
mp 39935 40944 40372
mp 13738 40945 5550
refl 40413
law 40947
subst 40731 40413 20 40946 40948
subst 40730 20 40413 40949 40601
subst 40609 20 40410 40727 40950
subst 40422 40423 35130 40606 40951
* 8 1315
* 0 40953
* 136 17561
* 8 40955
* 0 40956
* 8 17414
* 0 40958
* 0 12526
* 8 17501
* 0 40961
* 151 17561
* 8 40963
* 0 40964
* 8 17428
* 0 40966
+ 40965 40967
+ 40962 40968
+ 40960 40969
+ 40959 40970
+ 40957 40971
+ 40954 40972
+ 15158 40973
= 0 40421
+ 40957 40959
+ 40954 40976
+ 15158 40977
+ 40970 40978
* 20 17561
* 8 40980
* 1056 1063
* 733 40982
* 20 40983
* 8 40984
+ 40985 35138
+ 40981 40986
+ 35136 40987
* 20 17428
* 8 40989
* 151 40982
* 20 40991
* 8 40992
* 20 17423
* 8 40994
+ 40993 40995
+ 40990 40996
+ 33789 40997
+ 40988 40998
= 40999 0
+ 40959 40969
+ 40957 41001
+ 40954 41002
+ 15158 41003
+ 40960 41004
+ 40995 40987
+ 40993 41006
+ 40990 41007
+ 33789 41008
+ 35136 41009
= 41010 0
+ 40960 41003
+ 15158 41012
+ 35136 41008
+ 33789 41014
+ 33789 0
= 41015 41016
= 41014 0
+ 40960 41002
+ 40954 41019
+ 35136 41007
+ 40990 41021
+ 40990 0
= 41022 41023
= 41021 0
+ 40960 41001
+ 40957 41026
+ 35136 41006
+ 40993 41028
+ 40993 0
= 41029 41030
+ 40995 0
+ 35136 41032
+ 35136 0
+ 40995 41034
= 41033 41035
+ 35157 11
+ 8 35159
= 41037 41038
all 41039
spec 37 40960 5550
spec 41040 40959 41041
spec 41036 40969 41042
refl 41027
law 41044
subst 41031 41026 40971 41043 41045
+ 35136 41030
+ 40993 41034
= 41047 41048
spec 41040 40957 41041
spec 41049 41001 41050
subst 41025 41027 40972 41046 41051
refl 41020
law 41053
subst 41024 41019 40972 41052 41054
+ 35136 41023
+ 40990 41034
= 41056 41057
spec 41040 40954 41041
spec 41058 41002 41059
subst 41018 41020 40973 41055 41060
refl 41013
law 41062
subst 41017 41012 40973 41061 41063
+ 35136 41016
+ 33789 41034
= 41065 41066
spec 41040 15158 41041
spec 41067 41003 41068
subst 41011 41013 40974 41064 41069
+ 40969 40978
+ 40960 41071
+ 40987 40998
+ 35136 41073
= 41074 41034
= 41073 0
+ 40959 40968
+ 40957 41077
+ 40954 41078
+ 15158 41079
+ 40962 41080
+ 40995 40986
+ 40993 41082
+ 40990 41083
+ 33789 41084
+ 40981 41085
= 41086 0
+ 40962 41079
+ 15158 41088
+ 40981 41084
+ 33789 41090
= 41091 41016
= 41090 0
+ 40962 41078
+ 40954 41094
+ 40981 41083
+ 40990 41096
= 41097 41023
= 41096 0
+ 40962 41077
+ 40957 41100
+ 40981 41082
+ 40993 41102
= 41103 41030
+ 40981 41032
+ 40981 0
+ 40995 41106
= 41105 41107
* 136 40982
* 20 41109
+ 41110 11
+ 41110 0
+ 8 41112
= 41111 41113
all 41114
spec 37 40962 5550
spec 41115 40959 41116
spec 41108 40968 41117
refl 41101
law 41119
subst 41104 41100 41001 41118 41120
+ 40981 41030
+ 40993 41106
= 41122 41123
spec 41115 40957 41116
spec 41124 41077 41125
subst 41099 41101 41002 41121 41126
refl 41095
law 41128
subst 41098 41094 41002 41127 41129
+ 40981 41023
+ 40990 41106
= 41131 41132
spec 41115 40954 41116
spec 41133 41078 41134
subst 41093 41095 41003 41130 41135
refl 41089
law 41137
subst 41092 41088 41003 41136 41138
+ 40981 41016
+ 33789 41106
= 41140 41141
spec 41115 15158 41116
spec 41142 41079 41143
subst 41087 41089 41004 41139 41144
+ 40968 40978
+ 40962 41146
+ 40986 40998
+ 40981 41148
= 41149 41106
= 41148 0
+ 40959 40967
+ 40957 41152
+ 40954 41153
+ 15158 41154
+ 40965 41155
+ 40995 35138
+ 40993 41157
+ 40990 41158
+ 33789 41159
+ 40985 41160
= 41161 0
+ 40965 41154
+ 15158 41163
+ 40985 41159
+ 33789 41165
= 41166 41016
= 41165 0
+ 40965 41153
+ 40954 41169
+ 40985 41158
+ 40990 41171
= 41172 41023
= 41171 0
+ 40965 41152
+ 40957 41175
+ 40985 41157
+ 40993 41177
= 41178 41030
+ 40985 41032
+ 40985 0
+ 40995 41181
= 41180 41182
* 1063 1208
* 1056 41184
* 136 41185
* 20 41186
+ 41187 11
+ 41187 0
+ 8 41189
= 41188 41190
all 41191
spec 37 40965 5550
spec 41192 40959 41193
spec 41183 40967 41194
refl 41176
law 41196
subst 41179 41175 41077 41195 41197
+ 40985 41030
+ 40993 41181
= 41199 41200
spec 41192 40957 41193
spec 41201 41152 41202
subst 41174 41176 41078 41198 41203
refl 41170
law 41205
subst 41173 41169 41078 41204 41206
+ 40985 41023
+ 40990 41181
= 41208 41209
spec 41192 40954 41193
spec 41210 41153 41211
subst 41168 41170 41079 41207 41212
refl 41164
law 41214
subst 41167 41163 41079 41213 41215
+ 40985 41016
+ 33789 41181
= 41217 41218
spec 41192 15158 41193
spec 41219 41154 41220
subst 41162 41164 41080 41216 41221
+ 40967 40978
+ 40965 41223
+ 35138 40998
+ 40985 41225
= 41226 41181
= 41225 0
+ 40967 40977
+ 15158 41229
+ 35138 40997
+ 33789 41231
= 41232 41016
= 41231 0
+ 40967 40976
+ 40954 41235
+ 35138 40996
+ 40990 41237
= 41238 41023
= 41237 0
+ 40967 40959
+ 40957 41241
+ 35138 40995
+ 40993 41243
= 41244 41030
+ 35138 0
+ 0 35138
= 41246 41247
spec 18 40967 5550
spec 41248 40959 41249
refl 41242
law 41251
subst 41245 41241 41152 41250 41252
+ 35138 41030
+ 40993 41246
= 41254 41255
* 136 35145
* 20 41257
+ 41258 11
+ 41258 0
+ 8 41260
= 41259 41261
all 41262
spec 37 40967 5550
spec 41263 40957 41264
spec 41256 40959 41265
subst 41240 41242 41153 41253 41266
refl 41236
law 41268
subst 41239 41235 41153 41267 41269
+ 35138 41023
+ 40990 41246
= 41271 41272
spec 41263 40954 41264
spec 41273 40976 41274
subst 41234 41236 41154 41270 41275
refl 41230
law 41277
subst 41233 41229 41154 41276 41278
+ 35138 41016
+ 33789 41246
= 41280 41281
spec 41263 15158 41264
spec 41282 40977 41283
subst 41228 41230 41155 41279 41284
refl 41224
law 41286
subst 41227 41223 41155 41285 41287
+ 40986 0
+ 40985 41246
= 41289 41290
+ 41187 8
+ 41292 0
= 41293 41188
all 41294
spec 26 40965 5550
spec 41295 40967 41296
spec 41291 40978 41297
subst 41151 41224 41156 41288 41298
subst 41151 41156 41080 41222 41299
refl 41147
law 41301
subst 41150 41146 41080 41300 41302
+ 40987 0
+ 40981 41289
= 41304 41305
+ 41110 8
+ 41307 0
= 41308 41111
all 41309
spec 26 40962 5550
spec 41310 40968 41311
spec 41306 40978 41312
subst 41076 41147 41081 41303 41313
subst 41076 41081 41004 41145 41314
refl 41072
law 41316
subst 41075 41071 41004 41315 41317
+ 40988 0
+ 35136 41304
= 41319 41320
+ 35157 8
+ 41322 0
= 41323 41037
all 41324
spec 26 40960 5550
spec 41325 40969 41326
spec 41321 40978 41327
subst 41000 41072 41005 41318 41328
subst 41000 41005 40974 41070 41329
+ 40970 40414
+ 40988 40420
= 41332 41319
= 40420 0
+ 15158 40959
* 11130 41335
+ 33789 40995
* 34204 41337
= 41338 0
+ 40954 40957
+ 41335 41340
+ 40990 40993
+ 41337 41342
= 41343 0
+ 40959 41340
+ 15158 41345
+ 40995 41342
+ 33789 41347
= 41348 41016
= 41347 0
+ 40959 40957
+ 40954 41351
+ 40995 40993
+ 40990 41353
= 41354 41023
+ 0 40995
= 41032 41356
spec 18 40959 5550
spec 41357 40957 41358
refl 41352
law 41360
subst 41355 41351 40976 41359 41361
+ 40995 41023
+ 40990 41032
= 41363 41364
* 136 17444
* 20 41366
+ 41367 11
+ 41367 0
+ 8 41369
= 41368 41370
all 41371
spec 37 40959 5550
spec 41372 40954 41373
spec 41365 40957 41374
subst 41350 41352 40977 41362 41375
refl 41346
law 41377
subst 41349 41345 40977 41376 41378
+ 41337 0
+ 33789 41032
= 41380 41381
* 20 1315
+ 41383 8
+ 41384 0
+ 41383 11
= 41385 41386
all 41387
spec 26 15158 5550
spec 41388 40959 41389
spec 41382 41340 41390
subst 41344 41346 40978 41379 41391
* 54 41335
* 733 41335
+ 41393 41394
* 54 41337
* 1056 41337
+ 41396 41397
= 41398 0
+ 41335 41394
+ 41337 41397
= 41401 41380
= 41397 0
* 733 15158
* 733 40959
+ 41404 41405
* 1056 33789
* 1056 40995
+ 41407 41408
= 41409 0
+ 40954 41405
+ 40990 41408
= 41412 41023
= 41408 0
* 733 40958
* 0 41415
* 1056 40994
* 8 41417
= 41418 62
= 41417 0
* 733 17414
* 8 41421
* 1056 17423
* 20 41423
= 41424 73
= 41423 0
* 1315 1056
* 17428 0
* 151 7703
= 41428 41429
spec 12549 733 12550
spec 41430 1056 41431
* 1555 1056
* 3629 1063
= 41434 18872
spec 35182 136 35183
refl 41433
law 41437
subst 41435 1555 1315 41436 41438
= 0 41434
* 3629 0
* 1056 4568
= 41441 41442
spec 35192 136 35193
spec 41443 1056 41444
subst 41440 41433 41421 41445 41438
subst 41426 41433 41427 41439 41446
subst 41426 41427 40955 41432 41447
refl 41422
law 41449
subst 41425 41421 40955 41448 41450
* 828 17414
spec 35203 17414 35204
* 4534 17414
* 14899 17423
* 0 17423
= 41455 41456
refl 41454
law 41458
subst 41457 4534 828 35210 41459
= 0 41455
spec 35215 17414 35216
subst 41461 41454 41415 41462 41459
subst 41420 41454 41452 41460 41463
subst 41420 41452 41422 41453 41464
subst 41420 41422 40956 41451 41465
refl 41416
law 41467
subst 41419 41415 40956 41466 41468
* 10622 40958
* 1355 0
* 8 7703
= 41471 41472
spec 88 733 10574
spec 41473 40958 41474
* 4536 40958
* 17573 40994
* 0 40994
= 41477 41478
spec 35182 0 35183
refl 41476
law 41481
subst 41479 4536 10622 41480 41482
= 0 41477
spec 35192 0 35193
spec 20285 40958 41485
subst 41484 41476 41405 41486 41482
subst 41414 41476 41470 41483 41487
subst 41414 41470 41416 41475 41488
subst 41414 41416 40957 41469 41489
refl 41411
law 41491
subst 41413 41405 40957 41490 41492
+ 0 41408
= 41409 41494
= 41407 0
* 733 3362
* 0 41497
* 1056 4721
* 8 41499
= 41500 62
= 41499 0
* 8 1555
* 20 3629
= 41504 73
refl 41503
law 41506
subst 41505 1555 1315 41436 41507
* 828 136
spec 35203 136 35204
* 4534 136
* 14899 151
= 41512 10521
refl 41511
law 41514
subst 41513 4534 828 35210 41515
= 0 41512
spec 35215 136 35216
subst 41517 41511 41497 41518 41515
subst 41502 41511 41509 41516 41519
subst 41502 41509 41503 41510 41520
subst 41502 41503 40953 41508 41521
refl 41498
law 41523
subst 41501 41497 40953 41522 41524
* 10622 3362
spec 41473 3362 41474
* 4536 3362
* 17573 4721
* 0 4721
= 41529 41530
refl 41528
law 41532
subst 41531 4536 10622 41480 41533
= 0 41529
spec 20285 3362 41485
subst 41535 41528 41404 41536 41533
subst 41496 41528 41526 41534 41537
subst 41496 41526 41498 41527 41538
subst 41496 41498 40954 41525 41539
refl 41406
law 41541
subst 41495 41404 40954 41540 41542
subst 41410 41411 41340 41493 41543
* 1056 41016
+ 41407 7703
= 41545 41546
spec 19997 15158 19998
spec 41547 40959 41548
subst 41403 41406 41340 41544 41549
refl 41400
law 41551
subst 41402 41394 41340 41550 41552
+ 0 41397
= 41398 41554
= 41396 0
* 54 15158
* 54 40959
+ 41557 41558
* 54 33789
* 54 40995
+ 41560 41561
= 41562 0
+ 15158 41558
+ 33789 41561
= 41565 41016
spec 59 40959 5550
refl 41564
law 41568
subst 41566 41558 40959 41567 41569
+ 0 41561
= 41562 41571
spec 59 15158 5550
refl 41559
law 41574
subst 41572 41557 15158 41573 41575
subst 41563 41564 41335 41570 41576
* 54 41016
+ 41560 58
= 41578 41579
spec 24201 15158 24202
spec 41580 40959 41581
subst 41556 41559 41335 41577 41582
refl 41395
law 41584
subst 41555 41393 41335 41583 41585
subst 41399 41400 41341 41553 41586
spec 40586 41335 40587
subst 41339 41395 41341 41587 41588
subst 41339 41341 40978 41392 41589
* 11130 40413
* 34204 40419
= 41592 40584
= 40419 0
* 0 1355
+ 67 41595
* 41596 136
* 35370 151
= 41598 0
* 41595 136
+ 15177 41600
* 35162 151
+ 33792 41602
= 41603 0
+ 15158 41600
+ 33789 41602
= 41606 41016
= 41602 0
* 1355 136
* 0 41609
* 18991 151
* 8 41611
= 41612 62
= 41611 0
* 8 6391
* 1063 151
* 20 41616
= 41617 73
spec 18873 136 18874
refl 41615
law 41620
subst 41618 6391 17414 41619 41621
spec 19040 136 19041
subst 41614 41615 40958 41622 41623
refl 41610
law 41625
subst 41613 41609 40958 41624 41626
* 35162 0
* 8 19038
= 41628 41629
spec 88 1355 10574
spec 41630 136 41631
subst 41608 41610 40959 41627 41632
refl 41605
law 41634
subst 41607 41600 40959 41633 41635
+ 0 41602
= 41603 41637
refl 41601
law 41639
subst 41638 15177 15158 15178 41640
subst 41604 41605 41335 41636 41641
* 35370 0
+ 14332 41628
= 41643 41644
+ 4726 8
* 41646 0
+ 12797 62
= 41647 41648
all 41649
spec 83 67 5550
spec 41650 41595 41651
spec 41645 136 41652
subst 41599 41601 41335 41642 41653
= 40419 10521
= 35131 0
+ 8 1355
* 41657 0
= 35439 0
+ 62 41471
= 35444 0
+ 67 41471
= 35448 32119
= 35443 0
* 8 18879
= 35452 0
* 67 1056
spec 14334 1056 14335
= 35457 18872
refl 3102
law 41670
subst 41669 62 67 13527 41671
= 0 35457
spec 87 1056 14344
subst 41673 3102 41665 41674 41671
subst 41666 3102 41667 41672 41675
subst 41666 41667 41595 41668 41676
= 35468 73
refl 41472
law 41679
subst 41678 7703 18879 18889 41680
spec 19040 0 19041
subst 41664 41472 41665 41681 41682
subst 41664 41665 41595 41677 41683
refl 41662
law 41685
subst 41663 41471 41595 41684 41686
+ 0 35443
= 35444 41688
refl 41660
law 41690
subst 41689 62 67 13527 41691
subst 41661 41662 41596 41687 41692
* 35438 0
+ 73 19038
= 41694 41695
spec 34926 1355 34927
spec 41696 0 41697
subst 41659 41660 41596 41693 41698
= 35131 67
= 35130 0
* 34204 8
= 35494 0
+ 809 17573
= 35497 0
+ 8 17573
= 35500 28
refl 41706
law 41708
subst 41707 17573 1355 19011 41709
= 35497 19970
spec 59 8 5550
refl 41704
law 41713
subst 41711 809 8 41712 41714
subst 41705 41706 41657 41710 41715
spec 34331 8 34332
subst 41703 41704 41657 41716 41717
= 35130 13524
refl 1693
law 41720
subst 41719 1307 34204 34221 41721
subst 41701 41702 41657 41718 41722
refl 40412
law 41724
subst 41700 1693 41657 41723 41725
subst 41656 41658 41596 41699 41726
subst 41655 40412 41596 41727 40948
subst 41594 41597 41335 41654 41728
refl 41591
law 41730
subst 41593 40413 41335 41729 41731
* 0 40419
= 40420 41733
refl 40414
law 41735
subst 41734 734 11130 32870 41736
subst 41334 41591 41336 41732 41737
subst 41334 41336 40978 41590 41738
refl 41331
law 41740
subst 41333 40414 40978 41739 41741
+ 0 40420
= 40421 41743
= 40418 0
+ 40960 40962
* 34204 41746
+ 35136 40981
* 34263 41748
= 41749 0
+ 41746 40968
+ 41748 0
+ 35136 41106
= 41752 41753
spec 41325 40962 41326
spec 41754 40968 41755
* 54 41746
* 1056 41746
+ 41757 41758
* 54 41748
* 1063 41748
+ 41760 41761
= 41762 0
+ 41746 41758
+ 41748 41761
= 41765 41752
= 41761 0
+ 40967 40965
spec 41248 40965 41249
* 1056 40960
* 1056 40962
+ 41770 41771
* 1063 35136
* 1063 40981
+ 41773 41774
= 41775 0
+ 40967 41771
+ 35138 41774
= 41778 41246
= 41774 0
* 1056 40961
* 0 41781
* 1063 40980
* 8 41783
= 41784 62
= 41783 0
* 1056 17501
* 8 41787
* 1063 17561
* 20 41789
= 41790 73
= 41789 0
* 151 12627
* 1063 1056
* 733 41794
= 41795 4536
spec 18873 733 18874
refl 41793
law 41798
subst 41796 12627 17561 41797 41799
* 17428 733
* 17524 0
* 733 7830
= 41802 41803
spec 20286 1056 20287
spec 41804 733 41805
* 3629 733
* 28371 1056
= 41808 18879
spec 18873 151 18874
refl 41807
law 41811
subst 41809 3629 17428 41810 41812
= 0 41808
* 28371 0
* 1063 4536
= 41815 41816
spec 18900 151 18901
spec 41817 733 41818
subst 41814 41807 41787 41819 41812
subst 41792 41807 41801 41813 41820
subst 41792 41801 41793 41806 41821
subst 41792 41793 40963 41800 41822
refl 41788
law 41824
subst 41791 41787 40963 41823 41825
* 1355 17501
spec 19040 17501 19041
* 17573 17501
* 19008 17561
* 0 17561
= 41830 41831
refl 41829
law 41833
subst 41832 17573 1355 19011 41834
= 0 41830
spec 19052 17501 19053
subst 41836 41829 41781 41837 41834
subst 41786 41829 41827 41835 41838
subst 41786 41827 41788 41828 41839
subst 41786 41788 40964 41826 41840
refl 41782
law 41842
subst 41785 41781 40964 41841 41843
* 18879 40961
spec 18883 40961 18884
* 7703 40961
* 6533 40980
* 0 40980
= 41848 41849
refl 41847
law 41851
subst 41850 7703 18879 18889 41852
= 0 41848
spec 18896 40961 18902
subst 41854 41847 41771 41855 41852
subst 41780 41847 41845 41853 41856
subst 41780 41845 41782 41846 41857
subst 41780 41782 40965 41844 41858
refl 41777
law 41860
subst 41779 41771 40965 41859 41861
+ 0 41774
= 41775 41863
= 41773 0
* 1056 12526
* 0 41866
* 1063 4716
* 8 41868
= 41869 62
= 41868 0
* 8 3629
= 35392 73
refl 41872
law 41874
subst 41873 3629 17428 41810 41875
* 1355 151
spec 19040 151 19041
* 17573 151
* 19008 733
= 41880 10622
refl 41879
law 41882
subst 41881 17573 1355 19011 41883
= 0 41880
spec 19052 151 19053
subst 41885 41879 41866 41886 41883
subst 41871 41879 41877 41884 41887
subst 41871 41877 41872 41878 41888
subst 41871 41872 40966 41876 41889
refl 41867
law 41891
subst 41870 41866 40966 41890 41892
* 18879 12526
spec 18883 12526 18884
* 7703 12526
* 6533 4716
* 0 4716
= 41897 41898
refl 41896
law 41900
subst 41899 7703 18879 18889 41901
= 0 41897
spec 18896 12526 18902
subst 41903 41896 41770 41904 41901
subst 41865 41896 41894 41902 41905
subst 41865 41894 41867 41895 41906
subst 41865 41867 40967 41893 41907
refl 41772
law 41909
subst 41864 41770 40967 41908 41910
subst 41776 41777 41768 41862 41911
* 1063 41034
+ 41773 7830
= 41913 41914
all 19252
spec 77 1056 5550
spec 41916 40960 41917
spec 41915 40962 41918
subst 41767 41772 41768 41912 41919
subst 41767 41768 40968 41769 41920
refl 41764
law 41922
subst 41766 41758 40968 41921 41923
+ 0 41761
= 41762 41925
= 41760 0
* 54 40960
* 54 40962
+ 41928 41929
* 54 35136
* 54 40981
+ 41931 41932
= 41933 0
+ 40960 41929
+ 35136 41932
= 41936 41034
spec 59 40962 5550
refl 41935
law 41939
subst 41937 41929 40962 41938 41940
+ 0 41932
= 41933 41942
spec 59 40960 5550
refl 41930
law 41945
subst 41943 41928 40960 41944 41946
subst 41934 41935 41746 41941 41947
* 54 41034
+ 41931 58
= 41949 41950
spec 24201 40960 24202
spec 41951 40962 41952
subst 41927 41930 41746 41948 41953
refl 41759
law 41955
subst 41926 41757 41746 41954 41956
subst 41763 41764 41751 41924 41957
spec 34331 41746 34332
subst 41750 41759 41751 41958 41959
subst 41750 41751 40970 41756 41960
* 34204 40410
* 34263 40417
= 41963 34329
= 40417 0
* 0 828
+ 67 41966
* 41967 151
+ 12792 18980
* 41969 733
= 41970 0
* 67 151
* 41966 151
+ 41972 41973
* 18980 733
+ 35375 41975
= 41976 0
+ 40960 41973
+ 35136 41975
= 41979 41034
= 41975 0
* 828 151
* 0 41982
* 18855 733
* 8 41984
= 41985 62
= 41984 0
* 8 12626
* 20 12627
= 41989 73
spec 35182 151 35183
refl 41988
law 41992
subst 41990 12626 17501 41991 41993
spec 35203 151 35204
subst 41987 41988 40961 41994 41995
refl 41983
law 41997
subst 41986 41982 40961 41996 41998
* 18980 0
* 8 18920
= 42000 42001
spec 88 828 10574
spec 42002 151 42003
subst 41981 41983 40962 41999 42004
refl 41978
law 42006
subst 41980 41973 40962 42005 42007
+ 0 41975
= 41976 42009
spec 14334 151 14335
refl 41974
law 42012
subst 42010 41972 40960 42011 42013
subst 41977 41978 41746 42008 42014
* 41969 0
+ 14332 42000
= 42016 42017
spec 41650 41966 41651
spec 42018 151 42019
subst 41971 41974 41746 42015 42020
= 40417 10622
= 40416 0
+ 0 10622
* 8 42024
* 20 41657
= 42026 0
* 8 10622
+ 62 42028
+ 72 18990
= 42030 0
+ 67 42028
+ 12792 18990
= 42033 32119
= 18990 0
* 67 733
spec 14334 733 14335
= 18996 18879
refl 2259
law 42039
subst 42038 62 67 13527 42040
= 0 18996
spec 87 733 14344
subst 42042 2259 42028 42043 42040
subst 42035 2259 42036 42041 42044
subst 42035 42036 41966 42037 42045
refl 42032
law 42047
subst 42034 42028 41966 42046 42048
+ 0 18990
= 42030 42050
refl 42029
law 42052
subst 42051 62 67 13527 42053
subst 42031 42032 41967 42049 42054
spec 34911 0 34912
spec 75 10622 42056
subst 42027 42029 41967 42055 42057
= 40416 73
= 1693 0
* 11130 0
= 41702 0
+ 58 4536
= 41704 0
+ 0 4536
= 41706 11
refl 42065
law 42067
subst 42066 4536 10622 41480 42068
= 41704 19966
refl 42063
law 42071
subst 42070 58 0 16306 42072
subst 42064 42065 42024 42069 42073
spec 40586 0 40587
subst 42062 42063 42024 42074 42075
= 1693 67
refl 12220
law 42078
subst 42077 734 11130 32870 42079
subst 42060 42061 42024 42076 42080
refl 40409
law 42082
subst 42059 12220 42024 42081 42083
subst 42023 42025 41967 42058 42084
subst 42022 40409 41967 42085 40726
subst 41965 41968 41746 42021 42086
refl 41962
law 42088
subst 41964 40410 41746 42087 42089
* 0 40417
= 40418 42091
refl 40411
law 42093
subst 42092 1307 34204 34221 42094
subst 41745 41962 41747 42090 42095
subst 41745 41747 40970 41961 42096
refl 40415
law 42098
subst 41744 40411 40970 42097 42099
subst 40422 41331 40979 41742 42100
subst 40422 40979 40974 41330 42101
subst 40975 40415 40974 42102 42099
* 8 17561
* 0 42104
+ 42105 41595
+ 41966 42106
+ 67 42107
* 42108 19719
* 20 40982
* 8 42110
+ 42111 35162
+ 18980 42112
+ 12792 42113
* 42114 19754
= 42115 0
+ 15158 40960
+ 42117 41003
+ 33789 35136
+ 42119 41008
= 42120 0
+ 42119 0
= 42122 41066
spec 41388 40960 41389
spec 42123 41003 42124
subst 42121 41013 40974 41064 42125
* 67 19719
* 42107 19719
+ 42127 42128
* 12792 19754
* 42113 19754
+ 42130 42131
= 42132 0
+ 42117 42128
+ 42119 42131
= 42135 42122
= 42131 0
+ 40954 40962
+ 42138 41078
+ 40990 40981
+ 42140 41083
= 42141 0
+ 42140 0
= 42143 41132
* 136 17524
* 20 42145
+ 42146 8
+ 42147 0
+ 42146 11
= 42148 42149
all 42150
spec 26 40954 5550
spec 42151 40962 42152
spec 42144 41078 42153
subst 42142 41095 41003 41130 42154
* 41966 19719
* 42106 19719
+ 42156 42157
* 18980 19754
* 42112 19754
+ 42159 42160
= 42161 0
+ 42138 42157
+ 42140 42160
= 42164 42143
= 42160 0
+ 40957 40965
+ 42167 41152
+ 40993 40985
+ 42169 41157
= 42170 0
+ 42169 0
= 42172 41200
* 733 41184
* 136 42174
* 20 42175
+ 42176 8
+ 42177 0
+ 42176 11
= 42178 42179
all 42180
spec 26 40957 5550
spec 42181 40965 42182
spec 42173 41152 42183
subst 42171 41176 41078 41198 42184
* 42105 19719
* 41595 19719
+ 42186 42187
* 42111 19754
* 35162 19754
+ 42189 42190
= 42191 0
+ 42167 42187
+ 42169 42190
= 42194 42172
= 42190 0
* 41595 151
+ 41600 42197
+ 41602 35376
= 42199 0
+ 40959 42197
+ 40995 35376
= 42202 41032
= 35376 0
* 0 41877
= 35387 62
= 35386 0
subst 42207 41872 40966 41876 41878
refl 42205
law 42209
subst 42206 41877 40966 42208 42210
spec 41630 151 41631
subst 42204 42205 40967 42211 42212
refl 42201
law 42214
subst 42203 42197 40967 42213 42215
+ 0 35376
= 42199 42217
refl 42198
law 42219
subst 42218 41600 40959 41633 42220
subst 42200 42201 41152 42216 42221
* 35162 152
+ 41602 41628
= 42223 42224
* 35164 11
* 35164 8
+ 42227 35408
= 42226 42228
all 42229
spec 77 41595 5550
spec 42230 136 42231
spec 42225 151 42232
subst 42196 42198 41152 42222 42233
refl 42193
law 42235
subst 42195 42187 41152 42234 42236
+ 0 42190
= 42191 42238
= 42189 0
* 42105 136
* 42105 151
+ 42241 42242
* 42111 151
* 42111 733
+ 42244 42245
= 42246 0
+ 40957 42242
+ 40993 42245
= 42249 41030
= 42245 0
* 42104 151
* 0 42252
* 42110 733
* 8 42254
= 42255 62
= 42254 0
* 17561 151
* 8 42258
* 40982 733
* 20 42260
= 42261 73
= 42260 0
* 733 17428
* 1056 17524
= 42265 0
* 17501 1056
* 17561 0
* 733 7703
= 42268 42269
spec 20286 733 20287
spec 42270 1056 42271
* 12626 1056
* 12627 1063
= 42274 18872
refl 42273
law 42276
subst 42275 12626 17501 41991 42277
= 0 42274
* 12627 0
* 1056 4536
= 42280 42281
spec 35192 151 35193
spec 42282 1056 42283
subst 42279 42273 42264 42284 42277
subst 42266 42273 42267 42278 42285
subst 42266 42267 40963 42272 42286
* 733 3629
* 1056 28371
= 42289 7703
refl 42288
law 42291
subst 42290 3629 17428 41810 42292
* 40982 0
* 1056 7830
= 42294 42295
spec 35192 1056 35193
spec 42296 151 42297
subst 42263 42288 42264 42293 42298
subst 42263 42264 40963 42287 42299
refl 42259
law 42301
subst 42262 42258 40963 42300 42302
* 42110 0
* 20 42294
= 42304 42305
spec 12689 17561 12690
spec 42306 151 42307
subst 42257 42259 40964 42303 42308
refl 42253
law 42310
subst 42256 42252 40964 42309 42311
* 42111 0
* 8 42304
= 42313 42314
spec 88 42104 10574
spec 42315 151 42316
subst 42251 42253 40965 42312 42317
refl 42248
law 42319
subst 42250 42242 40965 42318 42320
+ 0 42245
= 42246 42322
= 42244 0
* 42104 136
* 0 42325
* 42110 151
* 8 42327
= 42328 62
= 42327 0
* 17561 136
* 8 42331
* 40982 151
* 20 42333
= 42334 73
= 42333 0
* 733 6391
* 1056 41616
= 42338 7703
refl 42337
law 42340
subst 42339 6391 17414 41619 42341
spec 42296 136 42297
subst 42336 42337 41421 42342 42343
subst 42336 41421 40955 41448 42344
refl 42332
law 42346
subst 42335 42331 40955 42345 42347
spec 42306 136 42307
subst 42330 42332 40956 42348 42349
refl 42326
law 42351
subst 42329 42325 40956 42350 42352
spec 42315 136 42316
subst 42324 42326 40957 42353 42354
refl 42243
law 42356
subst 42323 42241 40957 42355 42357
subst 42247 42248 42167 42321 42358
* 42111 152
+ 42244 42313
= 42360 42361
* 136 41184
* 20 42363
* 42364 11
* 42364 8
* 42364 0
+ 42366 42367
= 42365 42368
all 42369
spec 77 42105 5550
spec 42370 136 42371
spec 42362 151 42372
subst 42240 42243 42167 42359 42373
refl 42188
law 42375
subst 42239 42186 42167 42374 42376
subst 42192 42193 42168 42237 42377
* 42112 0
+ 42313 41628
= 42379 42380
+ 42364 8
* 42382 0
+ 42367 62
= 42383 42384
all 42385
spec 83 42105 5550
spec 42386 41595 42387
spec 42381 19719 42388
subst 42166 42188 42168 42378 42389
subst 42166 42168 41078 42185 42390
refl 42163
law 42392
subst 42165 42157 41078 42391 42393
+ 0 42160
= 42161 42395
= 42159 0
* 41966 136
+ 42398 41973
* 18980 151
+ 42400 41975
= 42401 0
+ 40954 41973
+ 40990 41975
= 42404 41023
refl 42403
law 42406
subst 42405 41973 40962 42005 42407
= 42401 42009
= 42400 0
* 0 41509
* 18855 151
* 8 42412
= 42413 62
= 42412 0
subst 42415 41503 40953 41508 41510
refl 42411
law 42417
subst 42414 41509 40953 42416 42418
spec 42002 136 42003
subst 42410 42411 40954 42419 42420
refl 42399
law 42422
subst 42409 42398 40954 42421 42423
subst 42402 42403 42138 42408 42424
* 18980 152
+ 42400 42000
= 42426 42427
* 36588 11
* 36588 8
* 36588 0
+ 42430 42431
= 42429 42432
all 42433
spec 77 41966 5550
spec 42434 136 42435
spec 42428 151 42436
subst 42397 42399 42138 42425 42437
refl 42158
law 42439
subst 42396 42156 42138 42438 42440
subst 42162 42163 42139 42394 42441
* 42113 0
+ 42000 42379
= 42443 42444
+ 36588 8
* 42446 0
+ 42431 62
= 42447 42448
all 42449
spec 83 41966 5550
spec 42450 42106 42451
spec 42445 19719 42452
subst 42137 42158 42139 42442 42453
subst 42137 42139 41003 42155 42454
refl 42134
law 42456
subst 42136 42128 41003 42455 42457
+ 0 42131
= 42132 42459
= 42130 0
+ 15177 41972
+ 33792 35375
= 42463 0
+ 15158 41972
+ 33789 35375
= 42466 41016
refl 42465
law 42468
subst 42467 41972 40960 42011 42469
+ 0 35375
= 42463 42471
refl 42462
law 42473
subst 42472 15177 15158 15178 42474
subst 42464 42465 42117 42470 42475
* 12792 152
+ 33792 14332
= 42477 42478
* 4726 11
* 4726 8
+ 42481 12797
= 42480 42482
all 42483
spec 77 67 5550
spec 42484 136 42485
spec 42479 151 42486
subst 42461 42462 42117 42476 42487
refl 42129
law 42489
subst 42460 42127 42117 42488 42490
subst 42133 42134 42118 42458 42491
* 42114 0
+ 14332 42443
= 42493 42494
spec 41650 42107 41651
spec 42495 19719 42496
subst 42116 42129 42118 42492 42497
subst 42116 42118 40974 42126 42498
* 42108 1596
* 42114 2406
= 42501 42493
spec 11153 136 11154
refl 42500
law 42504
subst 42502 1596 19719 42503 42505
* 0 2406
= 40407 42507
= 40406 0
* 41657 42024
* 35438 41657
= 42511 0
+ 41967 42106
+ 41969 0
+ 18980 0
+ 12792 42515
= 42514 42516
+ 41646 0
+ 4726 11
= 42518 42519
all 42520
spec 26 67 5550
spec 42521 41966 42522
spec 42517 42106 42523
* 1355 42024
+ 42025 42525
* 18991 41657
+ 42026 42527
= 42528 0
+ 41967 42525
+ 41969 42527
= 42531 42514
= 42527 0
+ 41595 42105
+ 35162 0
+ 0 35162
= 42535 42536
spec 18 41595 5550
spec 42537 42105 42538
* 1355 10622
+ 41471 42540
* 18991 1355
+ 35443 42542
= 42543 0
+ 41595 42540
+ 35162 42542
= 42546 42535
= 42542 0
* 8 41831
* 8 40982
* 20 42550
= 42551 0
* 67 17561
spec 14334 17561 14335
* 62 17561
* 72 40982
* 0 40982
= 42556 42557
refl 42555
law 42559
subst 42558 62 67 13527 42560
= 0 42556
spec 87 17561 14344
subst 42562 42555 42549 42563 42560
subst 42552 42555 42553 42561 42564
subst 42552 42553 42105 42554 42565
* 1056 10622
* 8 42567
* 1063 1355
* 20 42569
= 42570 73
= 42569 0
* 0 12627
* 8 41794
= 42574 62
refl 42573
law 42576
subst 42575 12627 17561 41797 42577
* 18879 733
spec 18883 733 18884
* 7703 733
* 6533 1056
= 42582 18879
refl 42581
law 42584
subst 42583 7703 18879 18889 42585
= 0 42582
spec 18896 733 18902
subst 42587 42581 42567 42588 42585
subst 42572 42581 42579 42586 42589
subst 42572 42579 42573 42580 42590
subst 42572 42573 41831 42578 42591
refl 42568
law 42593
subst 42571 42567 41831 42592 42594
spec 19040 10622 19041
subst 42548 42568 42549 42595 42596
subst 42548 42549 42105 42566 42597
refl 42545
law 42599
subst 42547 42540 42105 42598 42600
+ 0 42542
= 42543 42602
refl 42541
law 42604
subst 42603 41471 41595 41684 42605
subst 42544 42545 42534 42601 42606
* 18991 11
+ 35443 19038
= 42608 42609
* 19205 11
* 19205 8
+ 42612 35399
= 42611 42613
all 42614
spec 77 1355 5550
spec 42615 0 42616
spec 42610 10622 42617
subst 42533 42541 42534 42607 42618
subst 42533 42534 42106 42539 42619
refl 42530
law 42621
subst 42532 42525 42106 42620 42622
+ 0 42527
= 42528 42624
refl 42526
law 42626
subst 42625 42025 41967 42058 42627
subst 42529 42530 42513 42623 42628
spec 41696 42024 41697
subst 42512 42526 42513 42629 42630
subst 42512 42513 42108 42524 42631
* 41657 12220
* 35438 1693
= 42634 41694
refl 42633
law 42636
subst 42635 12220 42024 42081 42637
* 0 1693
= 40406 42639
refl 39881
law 42641
subst 42640 1693 41657 41723 42642
subst 42509 42633 42510 42638 42643
subst 42509 42510 42108 42632 42644
refl 39882
law 42646
subst 42508 39881 42108 42645 42647
subst 40408 42500 42109 42506 42648
subst 40408 42109 40974 42499 42649
subst 40408 40974 40415 42103 42650
subst 40408 40415 35130 40952 42651
mp 39883 40405 42652
mp 39880 5550 42653
intro 42654
gen 42655
mp 14869 14870 42656
intro 42657
dne 42658
mp 39849 5550 42659
intro 42660
gen 42661
mp 14869 14870 42662
intro 42663
dne 42664
mp 39817 5550 42665
intro 42666
gen 42667
mp 14869 14870 42668
intro 42669
dne 42670
intro 42671
intro 42672
intro 42673
gen 42674
gen 42675
gen 42676
gen 42677
gen 42678
mp 2444 39792 42679
intro 42680
mp 1996 5550 5550
intro 42682
intro 42683
mp 1998 5550 42684
intro 42685
dne 42686
spec 1891 136 5550
mp 1819 42688 5550
intro 42689
mp 1893 42687 42690
= 13533 136
= 39570 151
* 758 1063
= 42694 733
* 12626 1208
= 42696 1056
* 12627 1241
= 42698 0
= 7840 1907
imp 42700 92
all 42701
imp 42702 92
+ 1912 1241
= 20 42704
imp 42705 92
all 42706
imp 42707 92
imp 42708 92
imp 42703 42709
imp 42710 92
imp 42711 92
imp 1903 42712
imp 42713 92
imp 42714 92
imp 823 42715
imp 42716 92
imp 42717 92
all 42718
imp 42719 92
imp 42720 92
all 42721
imp 42722 92
= 7940 6280
imp 42724 92
all 42725
imp 42726 92
+ 6285 1598
= 20 42728
imp 42729 92
all 42730
imp 42731 92
imp 42732 92
imp 42727 42733
imp 42734 92
imp 42735 92
imp 6277 42736
imp 42737 92
imp 42738 92
imp 823 42739
imp 42740 92
imp 42741 92
all 42742
imp 42743 92
imp 42744 92
all 42745
imp 42746 92
= 545 6280
imp 42748 92
all 42749
imp 42750 92
+ 6285 136
= 20 42752
imp 42753 92
all 42754
imp 42755 92
imp 42756 92
imp 42751 42757
imp 42758 92
imp 42759 92
imp 6277 42760
imp 42761 92
imp 42762 92
imp 823 42763
imp 42764 92
imp 42765 92
all 42766
imp 42767 92
imp 42768 92
all 42769
imp 42770 92
imp 42771 10009
imp 42747 42772
= 545 6479
imp 42774 92
all 42775
imp 42776 92
+ 6484 136
= 20 42778
imp 42779 92
all 42780
imp 42781 92
imp 42782 92
imp 42777 42783
imp 42784 92
imp 42785 92
imp 6476 42786
imp 42787 92
imp 42788 92
imp 823 42789
imp 42790 92
imp 42791 92
all 42792
imp 42793 92
imp 42794 92
all 42795
imp 42796 92
imp 42797 128
imp 6504 42798
all 42799
spec 2162 1598 5550
spec 42800 1056 42801
spec 42773 20 42802
mp 42723 42803 5550
mp 1932 42804 5550
subst 14762 1056 20 42805 22508
* 10622 1241
= 42807 136
= 7717 1944
imp 42809 92
all 42810
imp 42811 92
+ 1949 1208
= 20 42813
imp 42814 92
all 42815
imp 42816 92
imp 42817 92
imp 42812 42818
imp 42819 92
imp 42820 92
imp 1940 42821
imp 42822 92
imp 42823 92
imp 823 42824
imp 42825 92
imp 42826 92
all 42827
imp 42828 92
imp 42829 92
all 42830
imp 42831 92
imp 1903 30408
imp 42833 92
imp 42834 92
imp 823 42835
imp 42836 92
imp 42837 92
all 42838
imp 42839 92
imp 42840 92
all 42841
imp 42842 92
imp 42843 17032
imp 42723 42844
imp 42771 128
imp 6305 42846
all 42847
spec 2162 1241 5550
spec 42848 733 42849
spec 42845 8 42850
mp 42832 42851 5550
mp 1969 42852 5550
subst 14712 733 8 42853 24271
* 73 1241
= 42855 136
= 1882 2233
imp 42857 92
all 42858
imp 42859 92
+ 2238 1063
= 20 42861
imp 42862 92
all 42863
imp 42864 92
imp 42865 92
imp 42860 42866
imp 42867 92
imp 42868 92
imp 2230 42869
imp 42870 92
imp 42871 92
imp 823 42872
imp 42873 92
imp 42874 92
all 42875
imp 42876 92
imp 42877 92
all 42878
imp 42879 92
= 7717 2198
imp 42881 92
all 42882
imp 42883 92
+ 2203 1208
= 20 42885
imp 42886 92
all 42887
imp 42888 92
imp 42889 92
imp 42884 42890
imp 42891 92
imp 42892 92
imp 2195 42893
imp 42894 92
imp 42895 92
imp 823 42896
imp 42897 92
imp 42898 92
all 42899
imp 42900 92
imp 42901 92
all 42902
imp 42903 92
imp 15122 22424
imp 42904 42905
imp 36239 128
imp 1969 42907
all 42908
spec 2162 1063 5550
spec 42909 151 42910
spec 42906 0 42911
mp 42880 42912 5550
= 1894 15967
= 12259 35340
= 151 1208
imp 42915 42916
= 11152 16
= 733 8
imp 42918 42919
all 42920
spec 49 136 5550
spec 42921 1063 42922
spec 42917 1241 42923
= 4307 0
= 0 16083
refl 15967
law 42927
subst 42926 15967 1598 5550 42928
subst 42925 1598 15967 42929 5550
mp 42914 42924 42930
subst 15957 136 1063 42931 5550
mp 13507 42913 42932
subst 4895 151 0 42933 8560
subst 42856 0 151 42934 5550
subst 42808 8 733 42854 42935
subst 42699 20 1056 42806 42936
intro 42937
mp 1971 5550 5550
intro 42939
intro 42940
mp 1973 5550 42941
intro 42942
dne 42943
mp 1971 42938 42944
intro 42945
mp 1719 5550 5550
intro 42947
intro 42948
mp 1973 5550 42949
intro 42950
dne 42951
mp 1719 42946 42952
intro 42953
mp 1974 5550 5550
intro 42955
intro 42956
mp 1976 5550 42957
intro 42958
dne 42959
mp 1974 42954 42960
intro 42961
mp 1969 5550 5550
intro 42963
intro 42964
mp 1976 5550 42965
intro 42966
dne 42967
mp 1969 42962 42968
intro 42969
mp 1977 5550 5550
intro 42971
intro 42972
mp 1979 5550 42973
intro 42974
dne 42975
mp 1977 42970 42976
intro 42977
mp 1932 5550 5550
intro 42979
intro 42980
mp 1979 5550 42981
intro 42982
dne 42983
mp 1932 42978 42984
intro 42985
mp 1980 5550 5550
intro 42987
intro 42988
mp 1982 5550 42989
intro 42990
dne 42991
mp 1980 42986 42992
intro 42993
mp 1895 5550 5550
intro 42995
intro 42996
mp 1982 5550 42997
intro 42998
dne 42999
mp 1895 42994 43000
intro 43001
mp 1983 43002 5550
mp 42697 5550 43003
intro 43004
gen 43005
mp 1985 5550 43006
intro 43007
dne 43008
mp 42695 5550 43009
intro 43010
gen 43011
mp 1988 5550 43012
intro 43013
dne 43014
mp 42693 5550 43015
intro 43016
gen 43017
mp 1991 5550 43018
intro 43019
dne 43020
mp 42692 5550 43021
intro 43022
gen 43023
mp 1994 42691 43024
intro 43025
dne 43026
intro 43027
intro 43028
intro 43029
intro 43030
intro 43031
gen 43032
gen 43033
gen 43034
gen 43035
gen 43036
gen 43037
gen 43038
mp 2175 42681 43039
intro 43040
= 448 3336
imp 43042 92
all 43043
imp 43044 92
+ 3341 151
= 20 43046
imp 43047 92
all 43048
imp 43049 92
imp 43050 92
imp 43045 43051
imp 43052 92
imp 43053 92
imp 16570 43054
imp 43055 92
imp 43056 92
imp 823 43057
imp 43058 92
imp 43059 92
all 43060
imp 43061 92
imp 43062 92
all 43063
imp 43064 92
imp 16581 128
imp 43065 43066
all 43067
all 43068
imp 2162 43069
all 43070
imp 2109 128
imp 2067 43072
all 43073
all 43074
ind 2162
spec 2110 8 5550
mp 2067 43077 5550
subst 775 54 0 39754 43078
intro 43079
intro 43080
gen 43081
gen 43082
mp 43075 43076 43083
= 20 266
imp 43085 92
imp 1719 43086
imp 43087 92
imp 43088 92
all 43089
imp 22663 1618
all 43091
all 43092
imp 43093 28907
imp 43094 92
imp 43095 92
imp 823 43096
imp 43097 92
imp 43098 92
all 43099
imp 43100 92
imp 43101 92
all 43102
imp 43103 92
= 8 742
imp 43105 92
imp 13465 43106
imp 43107 92
imp 43108 92
all 43109
imp 43110 92
imp 43104 43111
spec 2146 20 5550
spec 43112 8 43113
mp 43065 43114 5550
= 20 742
imp 43116 92
imp 13465 43117
imp 43118 92
imp 43119 92
all 43120
imp 43093 22667
imp 43122 92
imp 43123 92
imp 823 43124
imp 43125 92
imp 43126 92
all 43127
imp 43128 92
imp 43129 92
all 43130
imp 43131 92
imp 31877 22682
imp 43133 92
imp 43134 92
imp 823 43135
imp 43136 92
imp 43137 92
all 43138
imp 43139 92
imp 43140 92
all 43141
imp 43142 92
= 8 12220
imp 43144 92
imp 13738 43145
imp 43146 92
imp 43147 92
all 43148
imp 43149 92
imp 43143 43150
spec 2146 136 5550
spec 43151 8 43152
mp 43132 43153 5550
= 16633 0
mp 43116 5550 5550
intro 43156
intro 43157
mp 43118 5550 43158
intro 43159
dne 43160
subst 668 20 742 43161 10336
= 16633 12220
imp 13738 775
imp 1650 43164
imp 13831 128
imp 2536 43166
all 43167
spec 43168 8 5550
spec 43165 0 43169
= 136 739
imp 43171 92
imp 1685 43172
mp 1685 5550 5550
intro 43174
intro 43175
mp 43173 5550 43176
intro 43177
dne 43178
mp 1685 43170 43179
mp 13465 5550 5550
intro 43181
intro 43182
mp 43118 5550 43183
intro 43184
dne 43185
mp 13465 43180 43186
refl 739
law 43188
subst 43163 8 0 43187 43189
subst 43155 742 20 43162 43190
mp 43171 5550 5550
intro 43192
intro 43193
mp 43173 5550 43194
intro 43195
dne 43196
subst 10324 739 20 43191 43197
mp 11815 5550 43198
intro 43199
gen 43200
mp 43121 43154 43201
intro 43202
dne 43203
mp 40 5550 43204
intro 43205
gen 43206
mp 43090 43115 43207
intro 43208
dne 43209
intro 43210
intro 43211
gen 43212
gen 43213
intro 43214
gen 43215
mp 43071 43084 43216
mp 2163 43041 43217
intro 43218
imp 43090 92
= 136 742
imp 43221 92
imp 13465 43222
imp 43223 92
imp 43224 92
all 43225
imp 43226 92
s 16633
= 10 43228
imp 43229 92
all 43230
imp 43231 92
* 0 43228
+ 43233 8
= 136 43234
imp 43235 92
all 43236
imp 43237 92
imp 43238 92
imp 43232 43239
imp 43240 92
imp 43241 92
all 43242
= 733 296
imp 43244 92
all 43245
imp 43246 92
imp 43247 92
imp 285 43248
imp 43249 92
imp 43250 92
all 43251
imp 43252 92
all 43253
spec 313 8 5550
spec 43254 0 43255
spec 311 136 43256
= 151 12220
imp 43258 92
imp 13738 43259
imp 43260 92
imp 43261 92
all 43262
imp 43263 92
spec 43262 0 5550
= 151 816
imp 43266 92
all 43267
imp 43268 92
imp 43269 92
imp 814 43270
imp 43271 92
= 1056 296
imp 43273 92
all 43274
imp 43275 92
imp 43276 92
imp 285 43277
imp 43278 92
= 1056 1610
imp 43280 92
all 43281
imp 43282 92
imp 43283 92
imp 1609 43284
imp 43285 92
imp 43279 43286
imp 1689 43287
all 43288
all 43289
= 193 1694
imp 43291 92
all 43292
imp 43293 92
+ 1699 20
= 151 43295
imp 43296 92
all 43297
imp 43298 92
imp 43299 92
imp 43294 43300
imp 43301 92
imp 43302 92
imp 43290 43303
imp 43304 92
imp 43305 92
imp 43272 43306
imp 43307 92
imp 43308 92
all 43309
imp 43310 92
spec 13463 20 5550
* 831 151
s 43313
= 1605 43314
imp 43315 92
all 43316
imp 43317 92
* 0 43314
+ 43319 1603
= 733 43320
imp 43321 92
all 43322
imp 43323 92
imp 43324 92
imp 43318 43325
imp 43326 92
imp 1265 43327
imp 1428 43328
all 43329
all 43330
imp 43331 43242
imp 43332 92
imp 43333 92
imp 4049 43334
imp 43335 92
spec 43309 8 5550
mp 4049 5550 5550
+ 3413 0
= 43339 4101
imp 43340 92
all 43341
imp 43342 92
+ 4106 3092
= 1056 43344
imp 43345 92
all 43346
imp 43347 92
imp 43348 92
imp 43343 43349
imp 43350 92
imp 9939 43351
imp 4377 43352
= 1605 9357
imp 43354 92
all 43355
imp 43356 92
+ 9362 1603
= 1063 43358
imp 43359 92
all 43360
imp 43361 92
imp 43362 92
imp 43357 43363
imp 43364 92
imp 1072 43365
imp 20720 43366
all 43367
spec 43368 8 5550
spec 43353 0 43369
imp 13412 5544
imp 4301 43371
spec 24445 1056 24446
spec 43372 1307 43373
mp 1428 43374 5550
spec 126 1056 5550
mp 26243 43375 43376
mp 3331 43370 43377
mp 1265 43378 5550
intro 43379
intro 43380
gen 43381
gen 43382
mp 43331 5550 43383
mp 43241 43384 5550
intro 43385
mp 43333 43338 43386
intro 43387
mp 43336 43337 43388
intro 43389
mp 43311 43312 43390
intro 43391
mp 13465 5550 43392
+ 1449 0
* 2363 20
s 43395
= 43394 43396
imp 43397 92
all 43398
imp 43399 92
* 0 43396
+ 43401 1448
= 136 43402
imp 43403 92
all 43404
imp 43405 92
imp 43406 92
imp 43400 43407
imp 43408 92
= 448 43396
imp 43410 92
all 43411
imp 43412 92
+ 43401 151
= 136 43414
imp 43415 92
all 43416
imp 43417 92
imp 43418 92
imp 43413 43419
imp 43420 92
* 10903 136
s 43422
= 1622 43423
imp 43424 92
all 43425
imp 43426 92
* 0 43423
+ 43428 733
= 151 43429
imp 43430 92
all 43431
imp 43432 92
imp 43433 92
imp 43427 43434
imp 43435 92
= 10 43423
imp 43437 92
all 43438
imp 43439 92
+ 43428 8
= 151 43441
imp 43442 92
all 43443
imp 43444 92
imp 43445 92
imp 43440 43446
imp 43447 92
imp 43448 10324
imp 43436 43449
* 10960 151
s 43451
= 193 43452
imp 43453 92
all 43454
imp 43455 92
* 0 43452
+ 43457 20
= 733 43458
imp 43459 92
all 43460
imp 43461 92
imp 43462 92
imp 43456 43463
imp 43464 92
= 10 43452
imp 43466 92
all 43467
imp 43468 92
+ 43457 8
= 733 43470
imp 43471 92
all 43472
imp 43473 92
imp 43474 92
imp 43469 43475
imp 43476 92
imp 43477 128
imp 43465 43478
all 43479
imp 9939 128
imp 4099 43481
all 43482
all 43483
= 1063 1010
imp 43485 92
all 43486
imp 43487 92
imp 43488 92
imp 1008 43489
imp 43490 92
= 1063 1136
imp 43492 92
all 43493
imp 43494 92
imp 43495 92
imp 1135 43496
imp 43497 92
imp 43498 128
imp 43491 43499
all 43500
all 43501
all 43502
spec 1149 20 5550
spec 43503 8 43504
spec 43484 447 43505
spec 43480 136 43506
spec 43450 742 43507
mp 43421 43508 5550
s 40424
= 10 43510
imp 43511 92
all 43512
imp 43513 92
* 0 43510
+ 43515 8
= 151 43516
imp 43517 92
all 43518
imp 43519 92
imp 43520 92
imp 43514 43521
imp 43522 92
+ 1694 0
= 43524 43423
imp 43525 92
all 43526
imp 43527 92
+ 43428 1693
= 151 43529
imp 43530 92
all 43531
imp 43532 92
imp 43533 92
imp 43528 43534
imp 43535 92
imp 43523 43536
imp 23634 43537
imp 3331 43328
all 43539
spec 43540 151 5550
spec 43538 0 43541
spec 110 447 5550
mp 23623 43542 43543
mp 43241 43544 5550
mp 43409 43509 43545
mp 43221 43393 43546
intro 43547
mp 43224 43265 43548
intro 43549
mp 43264 5550 43550
intro 43551
gen 43552
mp 43243 43257 43553
intro 43554
dne 43555
intro 43556
mp 1412 5550 5550
intro 43558
intro 43559
mp 2112 5550 43560
intro 43561
dne 43562
mp 1412 43557 43563
intro 43564
mp 1783 5550 5550
intro 43566
intro 43567
mp 2112 5550 43568
intro 43569
dne 43570
mp 1783 43565 43571
intro 43572
mp 2113 5550 5550
intro 43574
intro 43575
mp 2115 5550 43576
intro 43577
dne 43578
mp 2113 43573 43579
intro 43580
mp 2115 5550 8994
intro 43582
dne 43583
mp 823 43581 43584
intro 43585
mp 2116 43586 5550
mp 43227 5550 43587
intro 43588
gen 43589
mp 2118 5550 43590
intro 43591
dne 43592
mp 43220 5550 43593
intro 43594
gen 43595
mp 2121 5550 43596
intro 43597
dne 43598
intro 43599
gen 43600
gen 43601
mp 2147 43219 43602
intro 43603
= 448 4036
imp 43605 92
all 43606
imp 43607 92
+ 4041 151
= 136 43609
imp 43610 92
all 43611
imp 43612 92
imp 43613 92
imp 43608 43614
imp 43615 92
imp 20922 12426
imp 43616 43617
= 193 5182
imp 43619 92
all 43620
imp 43621 92
+ 5187 20
= 151 43623
imp 43624 92
all 43625
imp 43626 92
imp 43627 92
imp 43622 43628
imp 43629 92
= 10 5182
imp 43631 92
all 43632
imp 43633 92
+ 5187 8
= 151 43635
imp 43636 92
all 43637
imp 43638 92
imp 43639 92
imp 43634 43640
imp 43641 92
imp 43642 128
imp 43630 43643
all 43644
= 1056 1136
imp 43646 92
all 43647
imp 43648 92
imp 43649 92
imp 1135 43650
imp 43651 92
imp 43652 128
imp 20878 43653
all 43654
all 43655
all 43656
spec 1149 8 5550
spec 43657 0 43658
spec 1147 1 43659
spec 43645 20 43660
spec 43618 54 43661
mp 1385 43662 5550
mp 823 43663 5550
intro 43664
mp 1385 5550 5550
intro 43666
intro 43667
mp 2099 5550 43668
intro 43669
dne 43670
mp 1385 43665 43671
intro 43672
mp 1755 5550 5550
intro 43674
intro 43675
mp 2099 5550 43676
intro 43677
dne 43678
mp 1755 43673 43679
intro 43680
mp 2100 5550 5550
intro 43682
intro 43683
mp 2102 5550 43684
intro 43685
dne 43686
mp 2100 43681 43687
intro 43688
mp 2102 5550 8994
intro 43690
dne 43691
mp 823 43689 43692
intro 43693
mp 2103 43694 5550
mp 4081 5550 43695
intro 43696
gen 43697
mp 2105 5550 43698
intro 43699
dne 43700
mp 415 5550 43701
intro 43702
gen 43703
mp 2108 5550 43704
intro 43705
dne 43706
intro 43707
gen 43708
mp 2111 43604 43709
intro 43710
* 58 54
= 43712 0
= 19726 8
+ 1 20
= 43715 20
= 43712 8
imp 4235 2016
imp 1855 2076
imp 43719 92
imp 43720 92
imp 37133 43721
imp 43722 92
imp 43723 92
all 43724
imp 43725 92
imp 43726 92
all 43727
imp 43728 92
imp 43729 92
all 43730
imp 43731 92
imp 43732 92
all 43733
imp 43734 92
imp 11428 43735
imp 43736 92
imp 43718 43737
imp 43738 92
imp 43717 43739
imp 2136 43740
imp 1766 43741
imp 2158 43742
imp 43716 43743
= 2018 136
imp 3015 2016
imp 2512 2076
imp 43747 92
imp 43748 92
imp 3021 43749
imp 43750 92
imp 43751 92
all 43752
imp 43753 92
imp 43754 92
all 43755
imp 43756 92
imp 43757 92
all 43758
imp 43759 92
imp 43760 92
all 43761
imp 43762 92
imp 3020 43763
imp 43764 92
imp 43746 43765
imp 43766 92
imp 2069 43767
imp 1719 43768
imp 2067 43769
imp 15924 43770
imp 43745 43771
all 43772
= 19721 151
imp 31909 2016
imp 2223 2076
imp 43776 92
imp 43777 92
imp 31911 43778
imp 43779 92
imp 43780 92
all 43781
imp 43782 92
imp 43783 92
all 43784
imp 43785 92
imp 43786 92
all 43787
imp 43788 92
imp 43789 92
all 43790
imp 43791 92
imp 13477 43792
imp 43793 92
imp 43775 43794
imp 43795 92
imp 2069 43796
imp 13465 43797
imp 2067 43798
imp 2043 43799
imp 43774 43800
all 43801
all 43802
imp 31974 2016
imp 2946 2076
imp 43805 92
imp 43806 92
imp 31980 43807
imp 43808 92
imp 43809 92
all 43810
imp 43811 92
imp 43812 92
all 43813
imp 43814 92
imp 43815 92
all 43816
imp 43817 92
imp 43818 92
all 43819
imp 43820 92
imp 31979 43821
imp 43822 92
imp 43804 43823
imp 43824 92
imp 2069 43825
imp 1719 43826
imp 2067 43827
imp 1650 43828
imp 37110 43829
all 43830
all 43831
all 43832
imp 37177 1887
imp 2067 1975
imp 43835 92
imp 43836 92
imp 1932 43837
imp 43838 92
imp 43839 92
imp 37183 43840
imp 43841 92
imp 43842 92
all 43843
imp 43844 92
imp 43845 92
all 43846
imp 43847 92
imp 43848 92
all 43849
imp 43850 92
imp 43851 92
all 43852
imp 43853 92
imp 37182 43854
imp 43855 92
imp 43834 43856
imp 43857 92
imp 1881 43858
imp 1719 43859
imp 2067 43860
imp 1855 43861
imp 37133 43862
all 43863
all 43864
all 43865
all 43866
spec 39523 1 39524
spec 43867 54 43868
spec 43833 8 43869
spec 43803 0 43870
spec 43773 54 43871
spec 43744 0 43872
spec 6 8 5550
mp 43714 43873 43874
mp 1780 43875 5550
mp 1766 43876 5550
mp 1780 43877 5550
* 809 54
= 43879 0
= 43879 55
refl 43712
law 43882
subst 43881 58 0 16306 43883
subst 43880 55 0 10692 43884
mp 43713 43878 43885
mp 37131 5550 43886
intro 43887
gen 43888
mp 1815 37673 43889
intro 43890
dne 43891
gen 43892
mp 2098 43711 43893
intro 43894
imp 10468 14485
imp 13538 43896
spec 14947 733 14948
spec 43897 1056 43898
mp 1886 43899 5550
mp 1893 43900 42690
mp 14921 14922 43901
intro 43902
dne 43903
intro 43904
mp 1888 5550 43905
imp 13831 6308
imp 43907 92
imp 43908 92
imp 2970 43909
imp 43910 92
imp 43911 92
imp 2946 43912
imp 43913 92
imp 43914 92
imp 13807 43915
imp 43916 92
imp 43917 92
all 43918
imp 43919 92
imp 43920 92
all 43921
imp 43922 92
imp 43923 92
all 43924
imp 43925 92
spec 1993 136 5550
imp 13739 92
imp 13738 43928
imp 43929 92
imp 43930 92
imp 2258 43931
imp 43932 92
imp 43933 92
imp 13714 43934
imp 43935 92
imp 43936 92
imp 13690 43937
imp 43938 92
imp 43939 92
all 43940
imp 43941 92
imp 43942 92
all 43943
imp 43944 92
spec 43924 20 5550
imp 13622 92
imp 13465 43947
imp 43948 92
imp 43949 92
imp 1855 43950
imp 43951 92
imp 43952 92
imp 13620 43953
imp 43954 92
imp 43955 92
imp 13596 43956
imp 43957 92
imp 43958 92
all 43959
imp 43960 92
spec 43943 8 5550
spec 43959 0 5550
mp 1819 5550 5550
mp 1855 5550 5550
mp 1881 42947 5550
intro 43966
mp 2337 37642 43967
intro 43968
mp 2454 43965 43969
intro 43970
mp 2457 43964 43971
intro 43972
mp 2460 43963 43973
intro 43974
mp 43961 43962 43975
intro 43976
mp 43945 43946 43977
intro 43978
mp 43926 43927 43979
intro 43980
intro 43981
mp 1996 43906 43982
intro 43983
intro 43984
intro 43985
intro 43986
intro 43987
intro 43988
gen 43989
gen 43990
gen 43991
gen 43992
gen 43993
gen 43994
gen 43995
mp 2011 43895 43996
intro 43997
imp 2122 92
all 43999
imp 44000 92
imp 1816 44001
all 44002
imp 2109 92
all 44004
imp 44005 92
ind 1816
spec 44004 54 5550
mp 1766 44008 5550
intro 44009
mp 44006 44007 44010
imp 16581 92
all 44012
imp 44013 92
spec 44012 61 5550
s 34776
+ 44016 0
= 44017 3336
imp 44018 92
all 44019
imp 44020 92
+ 3341 34776
= 20 44022
imp 44023 92
all 44024
imp 44025 92
imp 44026 92
imp 44021 44027
imp 44028 92
imp 44029 92
imp 16570 44030
imp 44031 92
imp 44032 92
imp 823 44033
imp 44034 92
imp 44035 92
all 44036
imp 44037 92
imp 44038 92
all 44039
imp 44040 92
imp 2136 44041
spec 1812 8 5550
spec 44042 0 44043
mp 1780 44044 5550
mp 1810 44015 44045
intro 44046
mp 44014 5550 44047
intro 44048
gen 44049
mp 1815 5550 44050
intro 44051
dne 44052
intro 44053
gen 44054
mp 44003 44011 44055
mp 1817 43998 44056
intro 44057
* 734 151
s 44059
+ 44060 0
= 44061 3336
imp 44062 92
all 44063
imp 44064 92
+ 3341 44059
= 20 44066
imp 44067 92
all 44068
imp 44069 92
imp 44070 92
imp 44065 44071
imp 44072 92
imp 44073 92
imp 16570 44074
imp 44075 92
imp 44076 92
imp 823 44077
imp 44078 92
imp 44079 92
all 44080
imp 44081 92
imp 44082 92
all 44083
imp 44084 92
* 1307 733
s 44086
+ 44087 0
= 44088 20456
imp 44089 92
all 44090
imp 44091 92
+ 20461 44086
= 20 44093
imp 44094 92
all 44095
imp 44096 92
imp 44097 92
imp 44092 44098
imp 44099 92
imp 44100 92
imp 43093 44101
imp 44102 92
imp 44103 92
imp 823 44104
imp 44105 92
imp 44106 92
all 44107
imp 44108 92
imp 44109 92
all 44110
imp 44111 92
imp 22663 20721
all 44113
all 44114
imp 44115 92
imp 44100 44116
imp 44117 92
imp 44118 92
all 44119
imp 44120 92
imp 44121 92
all 44122
imp 20720 20753
all 44124
all 44125
imp 44126 92
imp 20585 44127
imp 44128 92
imp 44129 92
all 44130
imp 44131 92
imp 44132 92
all 44133
imp 44134 92
spec 1231 261 20789
spec 44135 12225 44136
* 1658 1056
s 44138
+ 44139 0
= 44140 20572
imp 44141 92
all 44142
imp 44143 92
+ 20577 44138
= 20 44145
imp 44146 92
all 44147
imp 44148 92
imp 44149 92
imp 44144 44150
imp 44151 92
imp 44152 92
imp 31877 44153
imp 44154 92
imp 44155 92
imp 823 44156
imp 44157 92
imp 44158 92
all 44159
imp 44160 92
imp 44161 92
all 44162
imp 44163 92
* 1623 1063
s 44165
+ 44166 0
= 44167 20735
imp 44168 92
all 44169
imp 44170 92
+ 20740 44165
= 20 44172
imp 44173 92
all 44174
imp 44175 92
imp 44176 92
imp 44171 44177
imp 44178 92
imp 44179 92
imp 38786 44180
imp 44181 92
imp 44182 92
imp 823 44183
imp 44184 92
imp 44185 92
all 44186
imp 44187 92
imp 44188 92
all 44189
imp 44190 92
= 733 1610
imp 44192 92
all 44193
imp 44194 92
imp 44195 92
imp 1609 44196
imp 44197 92
imp 43250 44198
imp 20720 44199
all 44200
all 44201
= 136 44145
imp 44203 92
all 44204
imp 44205 92
imp 44206 92
imp 44144 44207
imp 44208 92
imp 44209 92
imp 44202 44210
imp 44211 92
imp 44212 92
imp 20864 44213
imp 44214 92
imp 44215 92
all 44216
imp 44217 92
spec 44189 8 5550
spec 44216 0 5550
= 255 1307
imp 44221 92
all 44222
imp 44223 92
imp 20906 20923
spec 44114 1 5550
spec 44225 54 44226
spec 259 733 5550
mp 44224 44227 44228
mp 5195 44229 5550
mp 823 5550 44230
= 8 1063
imp 44232 92
= 1605 11392
imp 44234 92
all 44235
imp 44236 92
+ 11397 1603
= 1056 44238
imp 44239 92
all 44240
imp 44241 92
imp 44242 92
imp 44237 44243
imp 44244 92
= 38773 1623
imp 44246 92
all 44247
imp 44248 92
= 393 1828
imp 44250 92
all 44251
imp 44252 92
imp 5225 4250
imp 44253 44254
imp 1217 11386
imp 20752 44256
all 44257
spec 44258 9 5550
spec 44255 61 44259
= 393 9
imp 44261 92
all 44262
imp 44263 92
imp 5544 44264
spec 199 9 5550
spec 44265 1063 44266
mp 1689 44267 5550
mp 44249 44260 44268
= 43339 5212
imp 44270 92
all 44271
imp 44272 92
+ 5217 3092
= 1063 44274
imp 44275 92
all 44276
imp 44277 92
imp 44278 92
imp 44273 44279
imp 44280 92
imp 11552 44281
imp 5411 44282
* 831 1063
s 44284
= 1605 44285
imp 44286 92
all 44287
imp 44288 92
* 0 44285
+ 44290 1603
= 1208 44291
imp 44292 92
all 44293
imp 44294 92
imp 44295 92
imp 44289 44296
imp 44297 92
imp 1217 44298
imp 1602 44299
all 44300
spec 44301 8 5550
spec 44283 0 44302
mp 1689 44303 5550
all 44258
imp 2633 1251
all 44306
all 44307
imp 1143 11552
imp 20473 44309
imp 44308 44310
imp 2303 21034
all 44312
all 44313
imp 11386 1217
imp 20752 44315
imp 44314 44316
all 44317
imp 1055 21064
all 44319
all 44320
imp 1258 21068
imp 44321 44322
all 44323
all 44324
= 1598 1065
imp 44326 92
all 44327
imp 44328 92
imp 44329 92
imp 1062 44330
imp 44331 92
imp 21086 44332
imp 1055 44333
all 44334
all 44335
= 1208 1162
imp 44337 92
all 44338
imp 44339 92
imp 44340 92
imp 1160 44341
imp 44342 92
imp 44343 21033
imp 1258 44344
imp 44336 44345
all 44346
all 44347
all 44348
imp 21110 1072
imp 1055 44350
all 44351
all 44352
imp 1265 21063
imp 1258 44354
imp 44353 44355
all 44356
all 44357
all 44358
all 44359
= 1933 1243
imp 44361 92
all 44362
imp 44363 92
imp 44364 92
imp 1240 44365
imp 44366 92
imp 44367 1072
imp 1055 44368
all 44369
all 44370
= 1941 1065
imp 44372 92
all 44373
imp 44374 92
imp 44375 92
imp 1062 44376
imp 44377 92
imp 1265 44378
imp 1258 44379
imp 44371 44380
all 44381
all 44382
all 44383
all 44384
all 44385
spec 1274 733 5550
spec 44386 151 44387
spec 44360 136 44388
spec 44349 20 44389
spec 44325 1658 44390
spec 44318 8 44391
spec 44311 0 44392
mp 44305 44393 5550
mp 22663 44394 5550
mp 303 44395 5550
mp 11386 44304 44396
mp 44245 44269 44397
intro 44398
imp 776 5544
imp 145 44400
spec 234 8 5550
spec 44401 1063 44402
spec 17136 1063 17137
mp 22663 44404 5550
mp 32108 44403 44405
mp 44233 44406 5550
mp 1689 44399 44407
mp 1617 5550 44408
intro 44409
* 9 20
s 44411
+ 44412 0
* 21433 151
s 44414
= 44413 44415
imp 44416 92
all 44417
imp 44418 92
* 0 44415
+ 44420 44411
= 733 44421
imp 44422 92
all 44423
imp 44424 92
imp 44425 92
imp 44419 44426
imp 44427 92
subst 580 8 1063 5550 11713
+ 1830 0
* 2637 151
s 44431
= 44430 44432
imp 44433 92
all 44434
imp 44435 92
* 0 44432
+ 44437 1829
= 733 44438
imp 44439 92
all 44440
imp 44441 92
imp 44442 92
imp 44436 44443
imp 44444 92
= 10 39884
imp 44446 92
all 44447
imp 44448 92
* 0 39884
+ 44450 8
= 151 44451
imp 44452 92
all 44453
imp 44454 92
imp 44455 92
imp 44449 44456
imp 44457 92
= 1882 39884
imp 44459 92
all 44460
imp 44461 92
+ 44450 1063
= 151 44463
imp 44464 92
all 44465
imp 44466 92
imp 44467 92
imp 44462 44468
imp 44469 92
= 7717 39910
imp 44471 92
all 44472
imp 44473 92
* 0 39910
+ 44475 1208
= 733 44476
imp 44477 92
all 44478
imp 44479 92
imp 44480 92
imp 44474 44481
imp 44482 92
= 10 39910
imp 44484 92
all 44485
imp 44486 92
+ 44475 8
= 733 44488
imp 44489 92
all 44490
imp 44491 92
imp 44492 92
imp 44487 44493
imp 44494 92
imp 44495 10009
imp 44483 44496
= 193 35533
imp 44498 92
all 44499
imp 44500 92
* 0 35533
+ 44502 20
= 1056 44503
imp 44504 92
all 44505
imp 44506 92
imp 44507 92
imp 44501 44508
imp 44509 92
= 10 35533
imp 44511 92
all 44512
imp 44513 92
+ 44502 8
= 1056 44515
imp 44516 92
all 44517
imp 44518 92
imp 44519 92
imp 44514 44520
imp 44521 92
imp 44522 128
imp 44510 44523
all 44524
imp 11552 128
imp 5210 44526
all 44527
all 44528
= 1208 1010
imp 44530 92
all 44531
imp 44532 92
imp 44533 92
imp 1008 44534
imp 44535 92
= 1208 1136
imp 44537 92
all 44538
imp 44539 92
imp 44540 92
imp 1135 44541
imp 44542 92
imp 44543 128
imp 44536 44544
all 44545
all 44546
all 44547
spec 1149 136 5550
spec 44548 20 44549
spec 44529 1063 44550
spec 44525 1056 44551
spec 44497 0 44552
* 1623 733
s 44554
= 1882 44555
imp 44556 92
all 44557
imp 44558 92
* 0 44555
+ 44560 1063
= 1056 44561
imp 44562 92
all 44563
imp 44564 92
imp 44565 92
imp 44559 44566
imp 44567 92
= 7717 1623
imp 44569 92
all 44570
imp 44571 92
= 7840 1828
imp 44573 92
all 44574
imp 44575 92
* 1828 1056
s 44577
= 10 44578
imp 44579 92
all 44580
imp 44581 92
* 0 44578
+ 44583 8
= 1063 44584
imp 44585 92
all 44586
imp 44587 92
imp 44588 92
imp 44582 44589
imp 44590 92
imp 44591 44495
imp 44576 44592
spec 44258 1063 5550
spec 44593 1056 44594
spec 110 1658 5550
mp 44572 44595 44596
mp 44568 44597 5550
mp 44470 44553 44598
= 193 973
imp 44600 92
all 44601
imp 44602 92
* 0 973
+ 44604 20
= 733 44605
imp 44606 92
all 44607
imp 44608 92
imp 44609 92
imp 44603 44610
imp 44611 92
subst 44612 8 1063 5550 5550
mp 44458 44599 44613
subst 44445 1056 0 44614 5550
subst 44428 1063 8 44429 44615
mp 1617 5550 44616
intro 44617
mp 44233 44410 44618
intro 44619
dne 44620
intro 44621
intro 44622
gen 44623
gen 44624
mp 43093 5550 44625
mp 44100 44626 5550
intro 44627
mp 44103 44231 44628
intro 44629
mp 44106 44220 44630
intro 44631
mp 44218 44219 44632
intro 44633
intro 44634
mp 44115 5550 5550
intro 44636
intro 44637
mp 44117 5550 44638
intro 44639
dne 44640
mp 44115 44635 44641
intro 44642
mp 44100 5550 5550
intro 44644
intro 44645
mp 44117 5550 44646
intro 44647
dne 44648
mp 44100 44643 44649
intro 44650
mp 44118 44651 5550
mp 44191 5550 44652
intro 44653
gen 44654
mp 44120 5550 44655
intro 44656
dne 44657
mp 44164 5550 44658
intro 44659
gen 44660
mp 44123 44137 44661
intro 44662
dne 44663
intro 44664
mp 1197 5550 5550
intro 44666
intro 44667
mp 1770 5550 44668
intro 44669
dne 44670
mp 1197 44665 44671
intro 44672
mp 1769 5550 5550
intro 44674
intro 44675
mp 1770 5550 44676
intro 44677
dne 44678
mp 1769 44673 44679
intro 44680
mp 1771 5550 5550
intro 44682
intro 44683
mp 1773 5550 44684
intro 44685
dne 44686
mp 1771 44681 44687
intro 44688
mp 1773 5550 8994
intro 44690
dne 44691
mp 823 44689 44692
intro 44693
mp 1774 44694 5550
mp 44112 5550 44695
intro 44696
gen 44697
mp 1776 5550 44698
intro 44699
dne 44700
mp 44085 5550 44701
intro 44702
gen 44703
mp 1779 5550 44704
intro 44705
dne 44706
intro 44707
gen 44708
gen 44709
mp 1813 44058 44710
intro 44711
= 54 296
imp 44713 92
all 44714
imp 44715 92
imp 44716 92
imp 285 44717
imp 44718 92
= 54 1610
imp 44720 92
all 44721
imp 44722 92
imp 44723 92
imp 1609 44724
imp 44725 92
imp 44719 44726
imp 827 44727
all 44728
all 44729
imp 21706 92
imp 44730 44731
imp 44732 92
imp 44733 92
imp 21706 44734
imp 44735 92
imp 44736 92
all 44737
imp 44738 92
spec 1764 54 5550
* 192 54
s 44741
= 10 44742
imp 44743 92
all 44744
imp 44745 92
* 0 44742
+ 44747 8
= 54 44748
imp 44749 92
all 44750
imp 44751 92
imp 44752 92
imp 44746 44753
imp 44754 92
* 831 54
s 44756
= 1605 44757
imp 44758 92
all 44759
imp 44760 92
* 0 44757
+ 44762 1603
= 54 44763
imp 44764 92
all 44765
imp 44766 92
imp 44767 92
imp 44761 44768
imp 44769 92
imp 44755 44770
imp 827 44771
all 44772
all 44773
imp 21773 92
imp 44774 44775
imp 44776 92
imp 44777 92
imp 21773 44778
imp 44779 92
spec 44737 54 5550
spec 205 8 5550
imp 115 5544
imp 4235 44783
spec 24445 1 24446
spec 44784 8 44785
mp 827 44786 5550
mp 14100 44787 14102
mp 39342 44782 44788
intro 44789
dne 44790
intro 44791
intro 44792
gen 44793
gen 44794
mp 44774 5550 44795
mp 21773 44796 21885
intro 44797
mp 44777 21886 44798
intro 44799
mp 44780 44781 44800
intro 44801
mp 44739 44740 44802
intro 44803
mp 1766 44712 44804
intro 44805
mp 1595 5550 37095
spec 16846 8 24447
mp 210 44808 5550
mp 228 44809 5550
mp 39342 44782 44810
intro 44811
dne 44812
intro 44813
mp 1746 44807 44814
intro 44815
intro 44816
gen 44817
gen 44818
mp 1752 44806 44819
intro 44820
imp 15823 1532
all 44822
all 44823
= 1557 15830
imp 44825 92
all 44826
imp 44827 92
+ 15835 1555
= 20 44829
imp 44830 92
all 44831
imp 44832 92
imp 44833 92
imp 44828 44834
imp 44835 92
imp 44836 92
imp 44824 44837
imp 44838 92
imp 44839 92
imp 823 44840
imp 44841 92
imp 44842 92
all 44843
imp 44844 92
imp 44845 92
all 44846
imp 44847 92
imp 27999 44848
all 44849
imp 1588 44850
all 44851
imp 15864 1444
all 44853
all 44854
= 22350 15869
imp 44856 92
all 44857
imp 44858 92
+ 15874 758
= 20 44860
imp 44861 92
all 44862
imp 44863 92
imp 44864 92
imp 44859 44865
imp 44866 92
imp 44867 92
imp 44855 44868
imp 44869 92
imp 44870 92
imp 823 44871
imp 44872 92
imp 44873 92
all 44874
imp 44875 92
imp 44876 92
all 44877
imp 44878 92
imp 31965 44879
all 44880
ind 1588
= 193 10174
imp 44883 92
all 44884
imp 44885 92
imp 44886 1532
all 44887
all 44888
* 32859 8
s 44890
= 545 44891
imp 44892 92
all 44893
imp 44894 92
* 0 44891
+ 44896 136
= 20 44897
imp 44898 92
all 44899
imp 44900 92
imp 44901 92
imp 44895 44902
imp 44903 92
imp 44904 92
imp 44889 44905
imp 44906 92
imp 44907 92
imp 823 44908
imp 44909 92
imp 44910 92
all 44911
imp 44912 92
imp 44913 92
all 44914
imp 44915 92
imp 827 1532
all 44917
all 44918
imp 44919 1386
imp 44920 92
imp 44921 92
imp 823 44922
imp 44923 92
imp 44924 92
all 44925
imp 44926 92
imp 44927 92
all 44928
imp 44929 92
imp 44930 325
spec 1399 136 5550
spec 44931 0 44932
mp 31965 44933 5550
subst 425 0 54 44934 10059
subst 17838 54 0 44935 34904
subst 16914 62 8 44936 16911
imp 27942 15786
imp 44938 92
imp 44939 92
imp 823 44940
imp 44941 92
imp 44942 92
all 44943
imp 44944 92
imp 44945 92
all 44946
imp 44947 92
= 0 12265
refl 15958
law 44950
subst 44949 15958 20 15960 44951
subst 44948 20 15958 44952 5550
subst 44916 8 62 44937 44953
intro 44954
gen 44955
mp 44881 44882 44956
imp 3331 28014
all 44958
all 44959
imp 44960 3350
imp 44961 92
imp 44962 92
imp 823 44963
imp 44964 92
imp 44965 92
all 44966
imp 44967 92
imp 44968 92
all 44969
imp 44970 92
imp 1689 28099
all 44972
all 44973
imp 44974 1708
imp 44975 92
imp 44976 92
imp 823 44977
imp 44978 92
imp 44979 92
all 44980
imp 44981 92
imp 44982 92
all 44983
imp 44984 92
= 8 18879
imp 44986 92
imp 44985 44987
imp 44988 92
imp 44989 92
all 44990
imp 44991 92
imp 44971 44992
imp 1311 28099
all 44994
all 44995
imp 44996 1413
imp 44997 92
imp 44998 92
imp 823 44999
imp 45000 92
imp 45001 92
all 45002
imp 45003 92
imp 45004 92
all 45005
imp 45006 92
= 8 18872
imp 45008 92
imp 31849 45009
imp 45010 92
imp 45011 92
all 45012
imp 45013 92
imp 45007 45014
all 45015
spec 1485 151 5550
spec 45016 8 45017
spec 44993 0 45018
mp 27999 45019 5550
+ 1241 1658
= 193 45021
imp 45022 92
all 45023
imp 45024 92
imp 45025 28014
all 45026
all 45027
+ 3630 0
+ 1063 734
s 45030
* 45031 8
s 45032
= 45029 45033
imp 45034 92
all 45035
imp 45036 92
* 0 45033
+ 45038 3629
= 20 45039
imp 45040 92
all 45041
imp 45042 92
imp 45043 92
imp 45037 45044
imp 45045 92
imp 45046 92
imp 45028 45047
imp 45048 92
imp 45049 92
imp 823 45050
imp 45051 92
imp 45052 92
all 45053
imp 45054 92
imp 45055 92
all 45056
imp 45057 92
+ 1598 1623
= 193 45059
imp 45060 92
all 45061
imp 45062 92
imp 45063 28099
all 45064
all 45065
s 15819
* 45067 8
s 45068
= 545 45069
imp 45070 92
all 45071
imp 45072 92
* 0 45069
+ 45074 136
= 20 45075
imp 45076 92
all 45077
imp 45078 92
imp 45079 92
imp 45073 45080
imp 45081 92
imp 45082 92
imp 45066 45083
imp 45084 92
imp 45085 92
imp 823 45086
imp 45087 92
imp 45088 92
all 45089
imp 45090 92
imp 45091 92
all 45092
imp 45093 92
* 670 733
* 768 1056
= 45096 0
* 136 10622
* 151 1355
= 45099 4568
subst 580 8 10622 5550 11713
refl 45098
law 45102
subst 45100 10622 8 45101 45103
* 0 1315
= 0 45099
= 45099 0
* 1475 733
spec 12532 733 12533
= 45096 18879
refl 45095
law 45111
subst 45110 670 1475 12538 45112
= 0 45096
spec 12545 733 12551
subst 45114 45095 45098 45115 45112
subst 45107 45095 45108 45113 45116
subst 45107 45108 45105 45109 45117
subst 45106 45098 45105 45118 45103
subst 45097 45108 45105 45109 45113
subst 45097 45105 45098 45119 45120
subst 45097 45098 172 45104 45121
* 41616 1241
s 45123
+ 45124 0
= 45125 3413
imp 45126 92
all 45127
imp 45128 92
+ 3418 45123
= 20 45130
imp 45131 92
all 45132
imp 45133 92
imp 45134 92
imp 45129 45135
imp 45136 92
imp 45137 92
imp 28134 45138
imp 45139 92
imp 45140 92
imp 823 45141
imp 45142 92
imp 45143 92
all 45144
imp 45145 92
imp 45146 92
all 45147
imp 45148 92
+ 733 261
= 0 45150
= 45150 0
+ 733 12230
= 45153 0
+ 54 1818
= 45155 255
refl 16200
law 45157
subst 45156 157 16139 16365 45158
spec 10712 20 10718
subst 45154 16200 16257 45159 45160
= 45150 2916
refl 16132
law 45163
subst 45162 192 16196 24233 45164
subst 45152 16197 16257 45161 45165
subst 45151 16132 16257 45166 45164
subst 16318 16257 16132 45167 16370
imp 15971 28014
all 45169
all 45170
= 22628 15977
imp 45172 92
all 45173
imp 45174 92
+ 15982 6391
= 20 45176
imp 45177 92
all 45178
imp 45179 92
imp 45180 92
imp 45175 45181
imp 45182 92
imp 45183 92
imp 45171 45184
imp 45185 92
imp 45186 92
imp 823 45187
imp 45188 92
imp 45189 92
all 45190
imp 45191 92
imp 45192 92
all 45193
imp 45194 92
imp 16087 28099
all 45196
all 45197
imp 45198 16106
imp 45199 92
imp 45200 92
imp 823 45201
imp 45202 92
imp 45203 92
all 45204
imp 45205 92
imp 45206 92
all 45207
imp 45208 92
s 16083
= 193 45210
imp 45211 92
all 45212
imp 45213 92
imp 45214 28099
all 45215
all 45216
s 19343
+ 45218 0
s 16011
* 45220 8
s 45221
= 45219 45222
imp 45223 92
all 45224
imp 45225 92
* 0 45222
+ 45227 19343
= 20 45228
imp 45229 92
all 45230
imp 45231 92
imp 45232 92
imp 45226 45233
imp 45234 92
imp 45235 92
imp 45217 45236
imp 45237 92
imp 45238 92
imp 823 45239
imp 45240 92
imp 45241 92
all 45242
imp 45243 92
imp 45244 92
all 45245
imp 45246 92
imp 45209 45247
imp 1311 28308
all 45249
all 45250
* 136 1598
s 45252
+ 45253 0
= 45254 1320
imp 45255 92
all 45256
imp 45257 92
+ 1325 45252
= 20 45259
imp 45260 92
all 45261
imp 45262 92
imp 45263 92
imp 45258 45264
imp 45265 92
imp 45266 92
imp 45251 45267
imp 45268 92
imp 45269 92
imp 823 45270
imp 45271 92
imp 45272 92
all 45273
imp 45274 92
imp 45275 92
all 45276
imp 45277 92
imp 28322 45278
all 45279
spec 1348 733 5550
spec 45280 157 45281
spec 45248 670 45282
s 18844
+ 45284 0
= 45285 16092
imp 45286 92
all 45287
imp 45288 92
+ 16097 18844
= 20 45290
imp 45291 92
all 45292
imp 45293 92
imp 45294 92
imp 45289 45295
imp 45296 92
imp 45297 92
imp 45198 45298
imp 45299 92
imp 45300 92
imp 823 45301
imp 45302 92
imp 45303 92
all 45304
imp 45305 92
imp 45306 92
all 45307
imp 45308 92
imp 44985 45309
spec 45310 0 5550
mp 28028 45311 5550
mp 45195 45283 45312
subst 45149 16003 16132 45168 45313
subst 45094 45095 172 45122 45314
intro 45315
mp 28029 5550 5550
intro 45317
intro 45318
mp 28031 5550 45319
intro 45320
dne 45321
mp 28029 45316 45322
intro 45323
mp 28028 5550 5550
intro 45325
intro 45326
mp 28031 5550 45327
intro 45328
dne 45329
mp 28028 45324 45330
intro 45331
mp 28032 45332 5550
mp 45058 5550 45333
intro 45334
gen 45335
mp 28034 45020 45336
intro 45337
dne 45338
intro 45339
gen 45340
intro 45341
gen 45342
mp 44852 44957 45343
intro 45344
gen 45345
gen 45346
gen 45347
mp 1593 44821 45348
intro 45349
imp 3334 43054
imp 45351 92
imp 45352 92
imp 823 45353
imp 45354 92
imp 45355 92
all 45356
imp 45357 92
imp 45358 92
all 45359
imp 45360 92
imp 3361 128
imp 45361 45362
all 45363
all 45364
imp 1514 45365
all 45366
imp 27923 2056
imp 45368 92
imp 45369 92
imp 823 45370
imp 45371 92
imp 45372 92
all 45373
imp 45374 92
imp 45375 92
all 45376
imp 45377 92
imp 27934 128
imp 45378 45379
all 45380
all 45381
ind 1514
spec 31966 8 31967
mp 45378 45384 5550
subst 775 54 0 31970 45385
intro 45386
intro 45387
gen 45388
gen 45389
mp 45382 45383 45390
= 20 10521
imp 45392 92
imp 27977 45393
imp 45394 92
imp 45395 92
all 45396
imp 31808 28030
imp 45398 92
imp 45399 92
all 45400
imp 45401 92
imp 33265 45402
imp 33359 1413
imp 45404 92
imp 45405 92
imp 823 45406
imp 45407 92
imp 45408 92
all 45409
imp 45410 92
imp 45411 92
all 45412
imp 45413 92
imp 33320 44987
imp 45415 92
imp 45416 92
all 45417
imp 45418 92
imp 45414 45419
all 45420
spec 1485 136 5550
spec 45421 20 45422
spec 45403 8 45423
mp 45361 45424 5550
= 20 10622
imp 45426 92
imp 31808 45427
imp 45428 92
imp 45429 92
all 45430
imp 28254 44987
imp 45432 92
imp 45433 92
all 45434
imp 45435 92
imp 33292 45436
spec 45016 136 45017
spec 45437 8 45438
mp 33254 45439 5550
= 18855 0
mp 45426 5550 5550
intro 45442
intro 45443
mp 45428 5550 45444
intro 45445
dne 45446
subst 668 20 10622 45447 10336
= 18855 18879
imp 28216 1674
imp 45450 92
imp 45451 92
imp 823 45452
imp 45453 92
imp 45454 92
all 45455
imp 45456 92
imp 45457 92
all 45458
imp 45459 92
imp 28254 775
imp 32964 45461
imp 32978 2525
imp 45463 92
imp 45464 92
imp 823 45465
imp 45466 92
imp 45467 92
all 45468
imp 45469 92
imp 45470 92
all 45471
imp 45472 92
imp 32989 128
imp 45473 45474
all 45475
spec 45476 8 5550
spec 45462 0 45477
= 136 828
imp 45479 92
imp 45460 45480
mp 45460 5550 5550
intro 45482
intro 45483
mp 45481 5550 45484
intro 45485
dne 45486
mp 45460 45478 45487
mp 31808 5550 5550
intro 45489
intro 45490
mp 45428 5550 45491
intro 45492
dne 45493
mp 31808 45488 45494
refl 828
law 45496
subst 45449 8 0 45495 45497
subst 45441 10622 20 45448 45498
mp 45479 5550 5550
intro 45500
intro 45501
mp 45481 5550 45502
intro 45503
dne 45504
subst 10324 828 20 45499 45505
mp 11815 5550 45506
intro 45507
gen 45508
mp 45431 45440 45509
intro 45510
dne 45511
mp 40 5550 45512
intro 45513
gen 45514
mp 45397 45425 45515
intro 45516
dne 45517
intro 45518
intro 45519
gen 45520
gen 45521
intro 45522
gen 45523
mp 45367 45391 45524
gen 45525
mp 1516 45350 45526
intro 45527
imp 45397 92
= 136 10622
imp 45530 92
imp 31808 45531
imp 45532 92
imp 45533 92
all 45534
imp 45535 92
= 151 18879
imp 45537 92
imp 28254 45538
imp 45539 92
imp 45540 92
all 45541
imp 45542 92
spec 45541 0 5550
= 1056 1524
imp 45545 92
all 45546
imp 45547 92
imp 45548 92
imp 1523 45549
imp 45550 92
imp 43279 45551
imp 1689 45552
all 45553
all 45554
imp 45555 43303
imp 45556 92
imp 45557 92
imp 43272 45558
imp 45559 92
imp 45560 92
all 45561
imp 45562 92
spec 31806 20 5550
= 1431 43314
imp 45565 92
all 45566
imp 45567 92
+ 43319 1429
= 733 45569
imp 45570 92
all 45571
imp 45572 92
imp 45573 92
imp 45568 45574
imp 45575 92
imp 1265 45576
imp 1428 45577
all 45578
all 45579
imp 45580 43242
imp 45581 92
imp 45582 92
imp 4049 45583
imp 45584 92
spec 45561 8 5550
= 1519 4101
imp 45587 92
all 45588
imp 45589 92
+ 4106 1517
= 1056 45591
imp 45592 92
all 45593
imp 45594 92
imp 45595 92
imp 45590 45596
imp 45597 92
imp 9939 45598
imp 4377 45599
= 28001 9357
imp 45601 92
all 45602
imp 45603 92
+ 9362 10533
= 1063 45605
imp 45606 92
all 45607
imp 45608 92
imp 45609 92
imp 45604 45610
imp 45611 92
imp 1072 45612
imp 20720 45613
all 45614
spec 45615 8 5550
spec 45600 0 45616
mp 3331 45617 43377
mp 1265 45618 5550
intro 45619
intro 45620
gen 45621
gen 45622
mp 45580 5550 45623
mp 43241 45624 5550
intro 45625
mp 45582 43338 45626
intro 45627
mp 45585 45586 45628
intro 45629
mp 45563 45564 45630
intro 45631
mp 31808 5550 45632
= 1357 43396
imp 45634 92
all 45635
imp 45636 92
+ 43401 1355
= 136 45638
imp 45639 92
all 45640
imp 45641 92
imp 45642 92
imp 45637 45643
imp 45644 92
spec 43450 10622 43507
mp 43421 45646 5550
= 1278 43423
imp 45648 92
all 45649
imp 45650 92
+ 43428 1276
= 151 45652
imp 45653 92
all 45654
imp 45655 92
imp 45656 92
imp 45651 45657
imp 45658 92
imp 43523 45659
imp 23634 45660
imp 3331 45577
all 45662
spec 45663 151 5550
spec 45661 0 45664
mp 23623 45665 43543
mp 43241 45666 5550
mp 45645 45647 45667
mp 45530 45633 45668
intro 45669
mp 45533 45544 45670
intro 45671
mp 45543 5550 45672
intro 45673
gen 45674
mp 43243 43257 45675
intro 45676
dne 45677
intro 45678
mp 1414 5550 43560
intro 45680
dne 45681
mp 1412 45679 45682
intro 45683
mp 1314 5550 5550
intro 45685
intro 45686
mp 1414 5550 45687
intro 45688
dne 45689
mp 1314 45684 45690
intro 45691
mp 1415 5550 5550
intro 45693
intro 45694
mp 1417 5550 45695
intro 45696
dne 45697
mp 1415 45692 45698
intro 45699
mp 1417 5550 8994
intro 45701
dne 45702
mp 823 45700 45703
intro 45704
mp 1418 45705 5550
mp 45536 5550 45706
intro 45707
gen 45708
mp 1420 5550 45709
intro 45710
dne 45711
mp 45529 5550 45712
intro 45713
gen 45714
mp 1423 5550 45715
intro 45716
dne 45717
intro 45718
gen 45719
gen 45720
gen 45721
mp 1486 45528 45722
intro 45723
mp 1387 5550 43668
intro 45725
dne 45726
mp 1385 43665 45727
intro 45728
mp 1373 5550 5550
intro 45730
intro 45731
mp 1387 5550 45732
intro 45733
dne 45734
mp 1373 45729 45735
intro 45736
mp 1388 5550 5550
intro 45738
intro 45739
mp 1390 5550 45740
intro 45741
dne 45742
mp 1388 45737 45743
intro 45744
mp 1390 5550 8994
intro 45746
dne 45747
mp 823 45745 45748
intro 45749
mp 1391 45750 5550
mp 4081 5550 45751
intro 45752
gen 45753
mp 1393 5550 45754
intro 45755
dne 45756
mp 415 5550 45757
intro 45758
gen 45759
mp 1396 5550 45760
intro 45761
dne 45762
intro 45763
gen 45764
gen 45765
mp 1400 45724 45766
intro 45767
imp 1424 92
all 45769
imp 45770 92
imp 1352 45771
all 45772
imp 1397 92
all 45774
imp 45775 92
ind 1352
spec 45774 54 5550
mp 862 45778 27797
intro 45779
mp 45776 45777 45780
imp 3361 92
all 45782
imp 45783 92
spec 45782 13524 5550
s 17414
+ 45786 0
= 45787 3336
imp 45788 92
all 45789
imp 45790 92
+ 3341 17414
= 20 45792
imp 45793 92
all 45794
imp 45795 92
imp 45796 92
imp 45791 45797
imp 45798 92
imp 45799 92
imp 3334 45800
imp 45801 92
imp 45802 92
imp 823 45803
imp 45804 92
imp 45805 92
all 45806
imp 45807 92
imp 45808 92
all 45809
imp 45810 92
imp 1474 45811
= 33331 1320
imp 45813 92
all 45814
imp 45815 92
+ 1325 18921
= 20 45817
imp 45818 92
all 45819
imp 45820 92
imp 45821 92
imp 45816 45822
imp 45823 92
imp 45824 92
imp 27988 45825
imp 45826 92
imp 45827 92
imp 823 45828
imp 45829 92
imp 45830 92
all 45831
imp 45832 92
imp 45833 92
all 45834
imp 45835 92
imp 1546 45836
all 45837
spec 1348 20 5550
spec 45838 8 45839
spec 45812 0 45840
mp 1306 45841 5550
mp 1345 45785 45842
intro 45843
mp 45784 5550 45844
intro 45845
gen 45846
mp 1351 5550 45847
intro 45848
dne 45849
intro 45850
gen 45851
mp 45773 45781 45852
gen 45853
mp 1354 45768 45854
intro 45855
s 17524
+ 45857 0
= 45858 20456
imp 45859 92
all 45860
imp 45861 92
+ 20461 17524
= 20 45863
imp 45864 92
all 45865
imp 45866 92
imp 45867 92
imp 45862 45868
imp 45869 92
imp 45870 92
imp 33243 45871
imp 45872 92
imp 45873 92
imp 823 45874
imp 45875 92
imp 45876 92
all 45877
imp 45878 92
imp 45879 92
all 45880
imp 45881 92
imp 45870 44116
imp 45883 92
imp 45884 92
all 45885
imp 45886 92
imp 45887 92
all 45888
spec 44135 4721 44136
s 35145
+ 45891 0
= 45892 20572
imp 45893 92
all 45894
imp 45895 92
+ 20577 35145
= 20 45897
imp 45898 92
all 45899
imp 45900 92
imp 45901 92
imp 45896 45902
imp 45903 92
imp 45904 92
imp 33270 45905
imp 45906 92
imp 45907 92
imp 823 45908
imp 45909 92
imp 45910 92
all 45911
imp 45912 92
imp 45913 92
all 45914
imp 45915 92
s 36722
+ 45917 0
= 45918 20735
imp 45919 92
all 45920
imp 45921 92
+ 20740 36722
= 20 45923
imp 45924 92
all 45925
imp 45926 92
imp 45927 92
imp 45922 45928
imp 45929 92
imp 45930 92
imp 33034 45931
imp 45932 92
imp 45933 92
imp 823 45934
imp 45935 92
imp 45936 92
all 45937
imp 45938 92
imp 45939 92
all 45940
imp 45941 92
= 733 28006
imp 45943 92
all 45944
imp 45945 92
imp 45946 92
imp 28005 45947
imp 45948 92
imp 43250 45949
imp 20720 45950
all 45951
all 45952
= 136 45897
imp 45954 92
all 45955
imp 45956 92
imp 45957 92
imp 45896 45958
imp 45959 92
imp 45960 92
imp 45953 45961
imp 45962 92
imp 45963 92
imp 20864 45964
imp 45965 92
imp 45966 92
all 45967
imp 45968 92
spec 45940 8 5550
spec 45967 0 5550
= 1519 11392
imp 45972 92
all 45973
imp 45974 92
+ 11397 1517
= 1056 45976
imp 45977 92
all 45978
imp 45979 92
imp 45980 92
imp 45975 45981
imp 45982 92
spec 44255 19236 44259
mp 44249 45984 44268
= 28001 5212
imp 45986 92
all 45987
imp 45988 92
+ 5217 10533
= 1063 45990
imp 45991 92
all 45992
imp 45993 92
imp 45994 92
imp 45989 45995
imp 45996 92
imp 11552 45997
imp 5411 45998
= 28086 44285
imp 46000 92
all 46001
imp 46002 92
+ 44290 28084
= 1208 46004
imp 46005 92
all 46006
imp 46007 92
imp 46008 92
imp 46003 46009
imp 46010 92
imp 1217 46011
imp 1602 46012
all 46013
spec 46014 8 5550
spec 45999 0 46015
mp 1689 46016 5550
mp 11386 46017 44396
mp 45983 45985 46018
intro 46019
mp 1689 46020 44407
mp 1531 5550 46021
intro 46022
* 20 1598
s 46024
+ 46025 0
= 46026 44415
imp 46027 92
all 46028
imp 46029 92
+ 44420 46024
= 733 46031
imp 46032 92
all 46033
imp 46034 92
imp 46035 92
imp 46030 46036
imp 46037 92
= 28001 44432
imp 46039 92
all 46040
imp 46041 92
+ 44437 10533
= 733 46043
imp 46044 92
all 46045
imp 46046 92
imp 46047 92
imp 46042 46048
imp 46049 92
subst 46050 1056 0 44614 5550
subst 46038 1063 8 44429 46051
mp 1531 5550 46052
intro 46053
mp 44233 46023 46054
intro 46055
dne 46056
intro 46057
intro 46058
gen 46059
gen 46060
mp 33243 5550 46061
mp 45870 46062 5550
intro 46063
mp 45873 44231 46064
intro 46065
mp 45876 45971 46066
intro 46067
mp 45969 45970 46068
intro 46069
intro 46070
mp 45883 5550 44638
intro 46072
dne 46073
mp 44115 46071 46074
intro 46075
mp 45870 5550 5550
intro 46077
intro 46078
mp 45883 5550 46079
intro 46080
dne 46081
mp 45870 46076 46082
intro 46083
mp 45884 46084 5550
mp 45942 5550 46085
intro 46086
gen 46087
mp 45886 5550 46088
intro 46089
dne 46090
mp 45916 5550 46091
intro 46092
gen 46093
mp 45889 45890 46094
intro 46095
dne 46096
intro 46097
mp 1296 5550 44668
intro 46099
dne 46100
mp 1197 46098 46101
intro 46102
mp 1294 5550 5550
intro 46104
intro 46105
mp 1296 5550 46106
intro 46107
dne 46108
mp 1294 46103 46109
intro 46110
mp 1297 5550 5550
intro 46112
intro 46113
mp 1299 5550 46114
intro 46115
dne 46116
mp 1297 46111 46117
intro 46118
mp 1299 5550 8994
intro 46120
dne 46121
mp 823 46119 46122
intro 46123
mp 1300 46124 5550
mp 45882 5550 46125
intro 46126
gen 46127
mp 1302 5550 46128
intro 46129
dne 46130
mp 33240 5550 46131
intro 46132
gen 46133
mp 1305 5550 46134
intro 46135
dne 46136
intro 46137
gen 46138
gen 46139
gen 46140
mp 1349 45856 46141
intro 46142
* 447 1056
s 46144
= 193 46145
imp 46146 92
all 46147
imp 46148 92
* 0 46145
+ 46150 20
= 1063 46151
imp 46152 92
all 46153
imp 46154 92
imp 46155 92
imp 46149 46156
imp 46157 92
= 10 46145
imp 46159 92
all 46160
imp 46161 92
+ 46150 8
= 1063 46163
imp 46164 92
all 46165
imp 46166 92
imp 46167 92
imp 46162 46168
imp 46169 92
imp 46170 128
imp 46158 46171
= 193 4128
imp 46173 92
all 46174
imp 46175 92
+ 4133 20
= 1208 46177
imp 46178 92
all 46179
imp 46180 92
imp 46181 92
imp 46176 46182
imp 46183 92
imp 10268 128
imp 46184 46185
all 46186
spec 9472 20 9493
spec 46187 0 46188
spec 46172 8 46189
imp 9731 46170
imp 2297 46191
imp 1201 21034
all 46193
spec 46194 20 5550
spec 46192 0 46195
mp 2627 46196 5550
mp 9562 46197 5550
mp 9939 46190 46198
mp 4099 46199 5550
subst 9731 0 8 46200 5550
mp 5498 5550 46201
intro 46202
gen 46203
mp 9564 9581 46204
intro 46205
dne 46206
intro 46207
intro 46208
intro 46209
gen 46210
gen 46211
gen 46212
gen 46213
gen 46214
gen 46215
gen 46216
mp 1275 46143 46217
intro 46218
imp 511 9614
all 46220
= 30289 8
imp 46222 92
all 46223
imp 46224 92
imp 46225 92
imp 46221 46226
imp 46227 92
imp 46228 92
imp 511 46229
imp 46230 92
imp 46231 92
all 46232
+ 2487 0
= 46234 8
imp 46235 92
all 46236
imp 46237 92
imp 46238 92
imp 890 46239
imp 46240 92
imp 46241 92
imp 511 46242
imp 46243 92
imp 46244 92
all 46245
imp 46246 92
spec 900 137 5550
spec 46247 8 46248
imp 1250 303
imp 1428 46250
all 46251
all 46252
imp 46253 92
imp 1498 46254
imp 46255 92
imp 46256 92
all 46257
imp 46258 92
imp 46259 92
all 46260
imp 46261 92
imp 1217 1169
imp 1201 46263
all 46264
all 46265
imp 46266 92
all 46267
imp 511 11736
all 46269
imp 1250 1169
imp 1428 46271
all 46272
all 46273
imp 46274 92
all 46275
imp 46276 92
imp 10458 46277
imp 46270 46278
imp 511 46279
imp 21033 1169
imp 1055 46281
all 46282
all 46283
imp 46284 92
all 46285
imp 46286 92
imp 10468 46287
imp 890 46288
imp 511 46289
all 46290
imp 21117 1169
imp 1055 46292
all 46293
all 46294
imp 46295 92
all 46296
imp 46297 92
imp 13412 46298
imp 890 46299
imp 511 46300
all 46301
all 46302
spec 1182 151 5550
spec 46303 136 46304
spec 46291 20 46305
spec 46280 0 46306
mp 511 46307 5550
mp 46221 46308 5550
= 2916 4269
imp 46310 92
all 46311
imp 46312 92
= 1889 2487
imp 46314 92
all 46315
imp 46316 92
imp 46238 10458
imp 46317 46318
spec 10471 16292 10472
spec 46319 0 46320
= 16292 16292
spec 46311 8 5550
refl 16292
law 46324
mp 46322 46323 46325
intro 46326
mp 46313 46321 46327
mp 46225 46328 5550
mp 9749 46309 46329
imp 21033 303
imp 1689 46331
all 46332
all 46333
imp 46334 92
imp 15912 46335
imp 46336 92
imp 46337 92
all 46338
imp 46339 92
imp 46340 92
all 46341
imp 46342 92
= 448 44016
imp 46344 92
all 46345
imp 46346 92
* 0 44016
+ 46348 151
= 8 46349
imp 46350 92
all 46351
imp 46352 92
imp 46353 92
imp 46347 46354
imp 46355 92
= 151 11379
imp 46357 92
all 46358
imp 46359 92
imp 46360 92
imp 11377 46361
imp 46362 92
= 136 11379
imp 46364 92
all 46365
imp 46366 92
imp 46367 92
imp 11377 46368
imp 46369 92
imp 46363 46370
imp 1428 46371
all 46372
all 46373
imp 46374 92
imp 46356 46375
imp 46376 92
imp 46377 92
all 46378
imp 511 9637
all 46380
imp 511 11829
all 46382
s 35071
= 193 46384
imp 46385 92
all 46386
imp 46387 92
* 0 46384
+ 46389 20
= 8 46390
imp 46391 92
all 46392
imp 46393 92
imp 46394 92
imp 46388 46395
imp 46396 92
= 733 1065
imp 46398 92
all 46399
imp 46400 92
imp 46401 92
imp 1062 46402
imp 46403 92
imp 46404 1079
imp 1689 46405
all 46406
all 46407
imp 46408 92
imp 46397 46409
imp 46410 92
imp 46411 92
all 46412
imp 46413 92
imp 887 46414
imp 46383 46415
imp 635 46416
imp 887 928
imp 511 46418
all 46419
= 8 4092
imp 46421 92
all 46422
imp 46423 92
imp 46424 92
imp 4090 46425
imp 46426 92
= 1056 1210
imp 46428 92
all 46429
imp 46430 92
imp 46431 92
imp 1207 46432
imp 46433 92
= 136 1210
imp 46435 92
all 46436
imp 46437 92
imp 46438 92
imp 1207 46439
imp 46440 92
imp 46434 46441
imp 1055 46442
all 46443
all 46444
imp 46445 92
imp 46427 46446
imp 46447 92
imp 46448 92
all 46449
imp 46450 92
imp 924 46451
imp 46420 46452
imp 920 46453
all 46454
spec 1095 0 5550
spec 1094 8 46456
spec 46455 136 46457
spec 46417 20 46458
mp 456 46459 5550
mp 46381 46460 5550
= 46234 20
imp 46462 92
all 46463
imp 46464 92
= 137 2487
imp 46466 92
all 46467
imp 46468 92
= 152 4256
imp 46470 92
all 46471
imp 46472 92
+ 4256 0
= 46474 8
imp 46475 92
all 46476
imp 46477 92
imp 46478 1154
imp 46473 46479
spec 9752 4269 9753
spec 46480 8 46481
+ 20 733
= 46483 4269
spec 46467 733 5550
spec 19263 733 19264
mp 46484 46485 46486
intro 46487
mp 46469 46482 46488
mp 46465 46489 5550
mp 141 46461 46490
imp 21063 303
imp 1654 46492
all 46493
all 46494
imp 46495 92
imp 28228 46496
imp 46497 92
imp 46498 92
all 46499
imp 46500 92
imp 46501 92
all 46502
imp 46503 92
spec 46502 0 5550
imp 1250 46370
imp 1428 46506
all 46507
all 46508
imp 46509 92
imp 46356 46510
imp 46511 92
spec 46338 20 5550
mp 46356 5550 5550
= 733 11545
imp 46515 92
all 46516
imp 46517 92
imp 46518 92
imp 11544 46519
imp 46520 92
= 151 11545
imp 46522 92
all 46523
imp 46524 92
imp 46525 92
imp 11544 46526
imp 46527 92
imp 46521 46528
imp 4301 46529
= 733 1210
imp 46531 92
all 46532
imp 46533 92
imp 46534 92
imp 1207 46535
imp 46536 92
imp 46434 46537
imp 1654 46538
all 46539
spec 46540 8 5550
spec 46530 0 46541
mp 1428 46542 5550
imp 24796 46521
imp 4301 46544
imp 21063 46434
imp 1654 46546
all 46547
spec 46548 8 5550
spec 46545 0 46549
mp 1428 46550 5550
mp 1250 46551 5550
mp 46363 46543 46552
intro 46553
intro 46554
gen 46555
gen 46556
mp 46509 46514 46557
intro 46558
mp 46512 46513 46559
intro 46560
mp 46340 46505 46561
intro 46562
intro 46563
mp 46374 5550 5550
intro 46565
intro 46566
mp 46376 5550 46567
intro 46568
dne 46569
mp 46374 46564 46570
intro 46571
intro 46514
intro 46573
mp 46376 5550 46574
intro 46575
dne 46576
mp 46356 46572 46577
intro 46578
mp 46377 46579 5550
mp 46504 5550 46580
intro 46581
gen 46582
mp 46379 46491 46583
intro 46584
dne 46585
mp 46343 5550 46586
intro 46587
gen 46588
mp 46268 46330 46589
intro 46590
dne 46591
intro 46592
mp 46225 5550 5550
intro 46594
intro 46595
mp 46227 5550 46596
intro 46597
dne 46598
mp 46225 46593 46599
intro 46600
mp 46221 5550 5550
intro 46602
intro 46603
mp 46227 5550 46604
intro 46605
dne 46606
mp 46221 46601 46607
intro 46608
mp 46228 5550 5550
intro 46610
intro 46611
mp 46230 5550 46612
intro 46613
dne 46614
mp 46228 46609 46615
intro 46616
mp 511 5550 5550
intro 46618
intro 46619
mp 46230 5550 46620
intro 46621
dne 46622
mp 511 46617 46623
intro 46624
mp 46231 46625 5550
mp 46262 5550 46626
intro 46627
gen 46628
mp 46233 46249 46629
intro 46630
dne 46631
gen 46632
gen 46633
gen 46634
gen 46635
mp 1234 46219 46636
intro 46637
imp 1217 46370
imp 4644 46639
all 46640
all 46641
imp 46642 92
all 46643
imp 46644 92
imp 887 46645
all 46646
spec 46646 8 5550
mp 11366 46648 12054
intro 46649
= 193 447
imp 46651 92
all 46652
imp 46653 92
imp 46654 46639
all 46655
all 46656
imp 46657 92
all 46658
imp 46659 92
imp 615 46660
imp 46646 46661
all 46662
imp 827 1170
all 46664
all 46665
imp 46666 92
all 46667
imp 46668 92
imp 14100 46669
ind 46646
= 1 296
imp 46672 92
all 46673
imp 46674 92
imp 46675 92
imp 285 46676
imp 46677 92
imp 11386 46678
imp 827 46679
all 46680
all 46681
spec 46667 1 5550
mp 46682 46683 44795
intro 46684
intro 46685
mp 46670 46671 46686
mp 887 5550 5550
imp 1250 1079
imp 16470 46689
all 46690
all 46691
imp 46692 92
all 46693
imp 46694 92
imp 21033 46441
imp 1311 46696
all 46697
all 46698
imp 46699 92
all 46700
imp 46701 92
= 193 5586
imp 46703 92
all 46704
imp 46705 92
+ 5591 20
= 8 46707
imp 46708 92
all 46709
imp 46710 92
imp 46711 92
imp 46706 46712
imp 46713 92
imp 46537 46441
imp 1201 46715
all 46716
all 46717
imp 46718 92
imp 46714 46719
imp 46720 92
imp 46721 92
all 46722
imp 9635 4706
imp 511 46724
all 46725
= 8 5609
imp 46727 92
all 46728
imp 46729 92
imp 46730 92
imp 5607 46731
imp 46732 92
= 1056 1243
imp 46734 92
all 46735
imp 46736 92
imp 46737 92
imp 1240 46738
imp 46739 92
= 136 1243
imp 46741 92
all 46742
imp 46743 92
imp 46744 92
imp 1240 46745
imp 46746 92
imp 46740 46747
imp 1428 46748
all 46749
all 46750
imp 46751 92
imp 46733 46752
imp 46753 92
imp 46754 92
all 46755
imp 46756 92
imp 9635 46757
imp 46726 46758
imp 6374 46759
imp 887 6339
imp 511 46761
all 46762
= 8 5491
imp 46764 92
all 46765
imp 46766 92
imp 46767 92
imp 5489 46768
imp 46769 92
= 1063 21026
imp 46771 92
all 46772
imp 46773 92
imp 46774 92
imp 21024 46775
imp 46776 92
= 136 21026
imp 46778 92
all 46779
imp 46780 92
imp 46781 92
imp 21024 46782
imp 46783 92
imp 46777 46784
imp 1055 46785
all 46786
all 46787
imp 46788 92
imp 46770 46789
imp 46790 92
imp 46791 92
all 46792
imp 46793 92
imp 9664 46794
imp 46763 46795
imp 6220 46796
all 46797
= 1208 1065
imp 46799 92
all 46800
imp 46801 92
imp 46802 92
imp 1062 46803
imp 46804 92
imp 46805 1079
imp 1055 46806
all 46807
all 46808
imp 46809 92
imp 1051 46810
imp 46811 92
imp 46812 92
all 46813
imp 46814 92
imp 887 46815
imp 1044 46816
imp 635 46817
all 46818
all 46819
spec 1095 8 5550
spec 46820 136 46821
spec 46798 20 46822
spec 46760 0 46823
mp 920 46824 5550
imp 5058 4706
imp 511 46826
spec 46827 0 5550
mp 511 46828 5550
spec 12070 733 12071
mp 924 46830 5550
mp 11722 46831 5550
mp 9664 46829 46832
intro 46833
intro 46834
gen 46835
mp 931 46825 46836
= 6375 151
imp 46838 92
all 46839
imp 46840 92
imp 13412 132
imp 32108 46842
spec 148 1056 11521
spec 46843 136 46844
imp 11734 13028
imp 1250 6343
all 46847
imp 9574 6412
all 46849
all 46850
spec 1100 1056 5550
spec 46851 733 46852
spec 46848 20 46853
spec 46846 0 46854
mp 11552 46855 5550
mp 5058 46845 46856
mp 46841 46857 5550
mp 924 46837 46858
imp 21063 46747
imp 3331 46860
all 46861
all 46862
imp 46863 92
all 46864
imp 46865 92
spec 46864 0 5550
= 8 733
imp 46868 92
= 1056 9461
imp 46870 92
all 46871
imp 46872 92
imp 46873 92
imp 9460 46874
imp 46875 92
= 151 9461
imp 46877 92
all 46878
imp 46879 92
imp 46880 92
imp 9460 46881
imp 46882 92
imp 46876 46883
imp 4403 46884
= 733 21026
imp 46886 92
all 46887
imp 46888 92
imp 46889 92
imp 21024 46890
imp 46891 92
imp 46777 46892
imp 1689 46893
all 46894
spec 46895 8 5550
spec 46885 0 46896
mp 1201 46897 5550
= 10 6050
imp 46899 92
all 46900
imp 46901 92
+ 6055 8
= 1820 46903
imp 46904 92
all 46905
imp 46906 92
imp 46907 92
imp 46902 46908
imp 46909 92
imp 46910 46876
imp 4403 46911
imp 21086 46777
imp 1689 46913
all 46914
spec 46915 8 5550
spec 46912 0 46916
mp 1201 46917 5550
mp 21033 46918 5550
mp 46537 46898 46919
intro 46920
spec 44401 733 44402
spec 17136 733 17137
mp 1311 46923 5550
mp 17887 46922 46924
mp 46869 46925 5550
mp 1201 46921 46926
mp 46441 5550 46927
intro 46928
= 193 26813
imp 46930 92
all 46931
imp 46932 92
+ 26818 20
= 151 46934
imp 46935 92
all 46936
imp 46937 92
imp 46938 92
imp 46933 46939
imp 46940 92
subst 580 8 733 5550 11713
= 10 11989
imp 46943 92
all 46944
imp 46945 92
+ 11994 8
= 1598 46947
imp 46948 92
all 46949
imp 46950 92
imp 46951 92
imp 46946 46952
imp 46953 92
* 1658 1208
s 46955
= 10 46956
imp 46957 92
all 46958
imp 46959 92
* 0 46956
+ 46961 8
= 151 46962
imp 46963 92
all 46964
imp 46965 92
imp 46966 92
imp 46960 46967
imp 46968 92
= 448 11989
imp 46970 92
all 46971
imp 46972 92
+ 11994 151
= 1598 46974
imp 46975 92
all 46976
imp 46977 92
imp 46978 92
imp 46973 46979
imp 46980 92
* 1658 1598
s 46982
= 1622 46983
imp 46984 92
all 46985
imp 46986 92
* 0 46983
+ 46988 733
= 1820 46989
imp 46990 92
all 46991
imp 46992 92
imp 46993 92
imp 46987 46994
imp 46995 92
= 10 46983
imp 46997 92
all 46998
imp 46999 92
+ 46988 8
= 1820 47001
imp 47002 92
all 47003
imp 47004 92
imp 47005 92
imp 47000 47006
imp 47007 92
imp 47008 10324
imp 46996 47009
* 1623 1820
s 47011
= 193 47012
imp 47013 92
all 47014
imp 47015 92
* 0 47012
+ 47017 20
= 1941 47018
imp 47019 92
all 47020
imp 47021 92
imp 47022 92
imp 47016 47023
imp 47024 92
= 10 47012
imp 47026 92
all 47027
imp 47028 92
+ 47017 8
= 1941 47030
imp 47031 92
all 47032
imp 47033 92
imp 47034 92
imp 47029 47035
imp 47036 92
imp 47037 128
imp 47025 47038
all 47039
= 10 5358
imp 47041 92
all 47042
imp 47043 92
+ 5363 8
= 1904 47045
imp 47046 92
all 47047
imp 47048 92
imp 47049 92
imp 47044 47050
imp 47051 92
imp 47052 128
imp 5371 47053
all 47054
all 47055
= 1933 1010
imp 47057 92
all 47058
imp 47059 92
imp 47060 92
imp 1008 47061
imp 47062 92
= 1933 1136
imp 47064 92
all 47065
imp 47066 92
imp 47067 92
imp 1135 47068
imp 47069 92
imp 47070 128
imp 47063 47071
all 47072
all 47073
all 47074
spec 1149 1241 5550
spec 47075 1208 47076
spec 47056 733 47077
spec 47040 136 47078
spec 47010 0 47079
mp 46981 47080 5550
mp 46954 47081 5550
subst 46969 136 0 47082 5550
intro 47083
* 9 1598
s 47085
= 193 47086
imp 47087 92
all 47088
imp 47089 92
* 0 47086
+ 47091 20
= 1820 47092
imp 47093 92
all 47094
imp 47095 92
imp 47096 92
imp 47090 47097
imp 47098 92
subst 14712 733 8 46942 24271
subst 47099 8 733 47100 5550
mp 46954 47084 47101
subst 46941 733 8 46942 47102
mp 46441 5550 47103
intro 47104
mp 46869 46929 47105
intro 47106
dne 47107
intro 47108
intro 47109
gen 47110
gen 47111
mp 46699 46867 47112
intro 47113
intro 47114
mp 46718 5550 5550
intro 47116
intro 47117
mp 46720 5550 47118
intro 47119
dne 47120
mp 46718 47115 47121
intro 47122
mp 46714 5550 5550
intro 47124
intro 47125
mp 46720 5550 47126
intro 47127
dne 47128
mp 46714 47123 47129
intro 47130
mp 46721 47131 5550
mp 46866 5550 47132
intro 47133
gen 47134
mp 46723 46859 47135
intro 47136
dne 47137
mp 46702 5550 47138
intro 47139
gen 47140
mp 11554 11571 47141
intro 47142
dne 47143
mp 46695 5550 47144
intro 47145
gen 47146
mp 46644 46688 47147
intro 47148
dne 47149
intro 47150
imp 210 132
imp 5536 47152
spec 148 217 11521
spec 47153 20 47154
spec 126 0 5550
mp 126 47155 47156
mp 615 47157 5550
mp 887 47151 47158
intro 47159
intro 47160
gen 47161
mp 46663 46687 47162
mp 46647 46650 47163
intro 47164
intro 47165
intro 47166
gen 47167
gen 47168
gen 47169
gen 47170
mp 1183 46638 47171
intro 47172
+ 1018 8
= 47174 733
imp 47175 92
all 47176
imp 47177 92
imp 47178 92
imp 1135 47179
imp 47180 92
+ 1018 20
= 47182 733
imp 47183 92
all 47184
imp 47185 92
imp 47186 92
imp 1008 47187
imp 47188 92
* 5586 0
+ 47190 136
= 47191 1056
imp 47192 92
all 47193
imp 47194 92
imp 47195 92
imp 5590 47196
imp 47197 92
+ 47190 8
= 47199 1056
imp 47200 92
all 47201
imp 47202 92
imp 47203 92
imp 9329 47204
imp 47205 92
imp 47206 775
imp 47198 47207
* 5603 0
+ 47209 20
= 47210 1063
imp 47211 92
all 47212
imp 47213 92
imp 47214 92
imp 5607 47215
imp 47216 92
= 10 5603
imp 47218 92
all 47219
imp 47220 92
+ 47209 8
= 47222 1063
imp 47223 92
all 47224
imp 47225 92
imp 47226 92
imp 47221 47227
imp 47228 92
imp 47229 128
imp 47217 47230
all 47231
= 1106 1208
imp 47233 92
all 47234
imp 47235 92
imp 47236 92
imp 1105 47237
imp 47238 92
= 267 1208
imp 47240 92
all 47241
imp 47242 92
imp 47243 92
imp 265 47244
imp 47245 92
imp 47246 128
imp 47239 47247
all 47248
all 47249
spec 1125 151 5550
spec 47250 280 47251
spec 47232 8 47252
spec 47208 0 47253
imp 9337 47206
* 1058 0
+ 47256 8
= 47257 1063
imp 47258 92
all 47259
imp 47260 92
imp 47261 92
imp 1062 47262
imp 47263 92
imp 1072 47264
all 47265
= 287 1208
imp 47267 92
all 47268
imp 47269 92
imp 47270 92
imp 285 47271
imp 47272 92
imp 9073 47273
all 47274
all 47275
spec 1130 151 5550
spec 47276 136 47277
spec 47266 20 47278
spec 47255 8 47279
mp 1017 47280 5550
mp 47189 47254 47281
spec 47255 0 47279
mp 1143 47283 5550
mp 47181 47282 47284
intro 47285
intro 47286
gen 47287
gen 47288
gen 47289
gen 47290
gen 47291
mp 1150 47173 47292
intro 47293
mp 285 5550 5550
intro 47295
intro 47296
mp 302 5550 47297
intro 47298
dne 47299
mp 285 5550 47300
mp 300 5550 5550
intro 47302
intro 47303
mp 302 5550 47304
intro 47305
dne 47306
spec 47184 0 5550
* 976 8
+ 47309 20
= 47310 0
subst 4895 151 296 5550 8560
= 47310 45
= 1018 1009
spec 69 281 5550
spec 47314 0 47315
refl 287
law 47317
subst 47313 286 295 47316 47318
subst 47311 296 151 47312 47319
mp 288 47308 47320
intro 47321
mp 47186 5550 47322
intro 47323
gen 47324
mp 299 47307 47325
intro 47326
dne 47327
mp 291 47301 47328
intro 47329
intro 47330
gen 47331
gen 47332
gen 47333
gen 47334
mp 1131 47294 47335
intro 47336
imp 744 92
all 47338
+ 739 20
= 740 47340
= 12259 19262
imp 47342 39552
spec 42921 20 42922
spec 47343 739 47344
+ 16633 151
= 47346 0
+ 12220 136
+ 16633 136
= 47348 47349
= 545 734
imp 47351 92
all 47352
imp 47353 92
+ 1448 136
= 47355 1056
+ 12220 151
= 47357 1056
imp 47358 228
imp 47356 47359
imp 38631 47360
+ 1693 151
= 47362 1063
+ 40728 733
= 47364 1063
imp 47365 228
imp 47363 47366
imp 38716 47367
all 47368
= 2910 1623
imp 47370 92
all 47371
imp 47372 92
+ 1659 733
= 47374 1208
+ 40607 20
= 47376 1208
imp 47377 228
imp 47375 47378
imp 47373 47379
all 47380
all 47381
+ 1624 136
= 47383 1241
* 1623 0
+ 47385 20
= 47386 1241
imp 47387 228
imp 47384 47388
imp 29616 47389
all 47390
all 47391
all 47392
= 740 1598
= 743 1598
imp 47395 228
imp 47394 47396
imp 738 47397
all 47398
all 47399
all 47400
all 47401
spec 752 733 5550
spec 47402 151 47403
spec 47393 20 47404
spec 47382 136 47405
spec 47369 0 47406
spec 47361 8 47407
mp 47354 47408 5550
mp 744 47409 5550
mp 741 47410 5550
mp 132 16753 47411
= 47346 1056
= 47348 1056
imp 47414 887
imp 47413 47415
imp 31068 47416
+ 1693 733
= 47418 1063
+ 40728 151
= 47420 1063
imp 47421 228
imp 47419 47422
imp 14477 47423
all 47424
+ 1659 1056
= 47426 1208
imp 47427 47378
imp 14481 47428
all 47429
all 47430
spec 47393 136 47404
spec 47431 20 47432
spec 47425 8 47433
spec 47417 0 47434
mp 738 47435 5550
mp 741 47436 5550
mp 744 47437 5550
mp 228 47412 47438
subst 580 8 0 47439 11713
subst 425 0 8 47440 10059
refl 47340
law 47442
subst 47350 8 0 47441 47443
= 0 47355
refl 743
law 47446
subst 47445 743 733 5550 47447
subst 17032 743 47340 47444 47448
subst 47347 733 47340 47449 5550
mp 47341 47345 47450
mp 11815 5550 47451
intro 47452
gen 47453
mp 47339 5550 47454
intro 47455
dne 47456
mp 40 5550 47457
intro 47458
gen 47459
mp 1109 5550 47460
intro 47461
dne 47462
intro 47463
mp 1117 5550 5550
intro 47465
intro 47466
mp 1119 5550 47467
intro 47468
dne 47469
mp 1117 47464 47470
intro 47471
mp 265 5550 5550
intro 47473
intro 47474
mp 1119 5550 47475
intro 47476
dne 47477
mp 265 47472 47478
intro 47479
mp 1120 47480 5550
intro 47481
mp 1110 5550 5550
intro 47483
intro 47484
mp 1112 5550 47485
intro 47486
dne 47487
mp 1110 47482 47488
intro 47489
mp 1105 5550 5550
intro 47491
intro 47492
mp 1112 5550 47493
intro 47494
dne 47495
mp 1105 47490 47496
intro 47497
mp 1113 47498 5550
intro 47499
intro 47500
gen 47501
gen 47502
gen 47503
gen 47504
mp 1126 47337 47505
intro 47506
+ 8 295
= 47508 151
spec 9346 295 5550
* 8 976
+ 20 47511
= 47512 0
spec 16219 295 16220
subst 47513 296 151 47312 47514
mp 47509 47510 47515
intro 47516
mp 9348 5550 47517
intro 47518
gen 47519
mp 299 47307 47520
intro 47521
dne 47522
intro 47523
gen 47524
gen 47525
gen 47526
gen 47527
mp 1101 47507 47528
intro 47529
* 21585 0
* 5586 20
s 47532
= 47531 47533
imp 47534 92
all 47535
imp 47536 92
imp 639 47537
all 47538
imp 47539 92
all 47540
imp 228 928
imp 511 47542
all 47543
* 9 1056
s 47545
* 47546 0
* 5197 20
s 47548
= 47547 47549
imp 47550 92
all 47551
imp 47552 92
imp 615 47553
all 47554
imp 47555 92
all 47556
imp 47557 92
imp 47544 47558
imp 920 47559
spec 990 20 5550
spec 47560 8 47561
mp 635 47562 5550
mp 1044 47563 5550
= 8 5592
imp 47565 92
all 47566
imp 47567 92
imp 47568 92
imp 5590 47569
imp 47570 92
imp 1217 46441
imp 1201 47572
all 47573
all 47574
imp 47575 92
imp 47571 47576
imp 47577 92
imp 47578 92
all 47579
imp 47580 92
s 47309
* 975 733
+ 47583 20
* 47582 47584
+ 733 47585
= 47586 1010
imp 47587 92
all 47588
imp 47589 92
imp 47590 92
imp 1008 47591
imp 47592 92
* 5603 136
s 47594
* 5602 1063
+ 47596 151
* 47595 47597
+ 1063 47598
= 47599 1065
imp 47600 92
all 47601
imp 47602 92
imp 47603 92
imp 1062 47604
imp 47605 92
imp 1072 47606
imp 1055 47607
all 47608
all 47609
imp 47610 92
imp 47593 47611
imp 47612 92
s 286
* 280 151
+ 47615 8
* 47614 47616
+ 151 47617
spec 47579 47618 5550
= 28 975
imp 47620 92
all 47621
imp 47622 92
imp 145 17135
spec 199 8 5550
spec 47624 280 47625
= 152 975
imp 47627 92
all 47628
imp 47629 92
imp 9749 145
imp 11718 47631
spec 5549 136 5551
spec 47632 280 47633
mp 2768 47634 5550
= 37324 975
imp 47636 92
all 47637
imp 47638 92
= 2916 5707
imp 47640 92
all 47641
imp 47642 92
imp 37369 9749
imp 47643 47644
spec 11933 5181 11934
spec 47645 280 47646
= 136 5181
spec 19826 5181 19827
= 0 5465
refl 5181
law 47651
subst 47650 5181 136 22547 47652
mp 47648 47649 47653
mp 37323 47647 47654
= 37361 739
imp 47656 92
all 47657
imp 47658 92
imp 9749 47659
imp 23454 47660
= 255 734
imp 47662 92
all 47663
imp 47664 92
= 37382 1448
imp 47666 92
all 47667
imp 47668 92
imp 132 47669
imp 47665 47670
all 47671
spec 37390 192 37391
spec 47672 136 47673
spec 47661 136 47674
mp 12982 47675 12992
mp 9325 47676 27179
mp 47639 47655 47677
mp 47630 47635 47678
mp 47623 47626 47679
mp 1008 5550 47680
* 0 47616
+ 47682 151
* 47683 281
+ 47684 8
= 47618 47685
spec 47588 47683 5550
s 1018
* 47688 47584
+ 733 47689
* 0 47584
+ 47691 733
* 47692 976
+ 47693 20
= 47690 47694
s 47190
* 5585 1056
+ 47697 8
* 47696 47698
+ 1056 47699
* 0 47698
+ 47701 1056
* 47702 5586
+ 47703 8
= 47700 47704
all 47705
s 47209
* 5602 20
+ 47708 8
* 47707 47709
+ 20 47710
* 0 47709
+ 47712 20
* 47713 5603
+ 47714 8
= 47711 47715
all 47716
all 47717
spec 1003 280 5550
spec 47718 151 47719
spec 47706 8 47720
spec 47695 0 47721
mp 47686 47687 47722
intro 47723
mp 47590 47681 47724
intro 47725
mp 47593 5550 47726
= 47256 47598
imp 47728 92
all 47729
imp 47730 92
* 5485 0
= 47732 8
imp 47733 92
all 47734
imp 47735 92
= 14198 5491
imp 47737 92
all 47738
imp 47739 92
imp 47740 92
imp 5489 47741
imp 47742 92
imp 47736 47743
imp 5498 47744
+ 47697 136
* 47533 47746
* 5982 0
= 47748 8
imp 47749 92
all 47750
imp 47751 92
+ 1241 8
= 47753 9778
imp 47754 92
all 47755
imp 47756 92
imp 47757 92
imp 9777 47758
imp 47759 92
imp 47752 47760
imp 9785 47761
all 47762
* 11665 0
= 47764 8
imp 47765 92
all 47766
imp 47767 92
+ 1598 8
= 47769 11671
imp 47770 92
all 47771
imp 47772 92
imp 47773 92
imp 11669 47774
imp 47775 92
imp 47768 47776
imp 11678 47777
all 47778
all 47779
+ 1820 8
= 47781 1010
imp 47782 92
all 47783
imp 47784 92
imp 47785 92
imp 1008 47786
imp 47787 92
imp 1022 47788
imp 24807 47789
all 47790
all 47791
all 47792
spec 1036 1056 5550
spec 47793 733 47794
spec 47780 8 47795
spec 47763 0 47796
spec 47745 47747 47797
mp 1072 47798 5550
= 47256 47595
imp 47800 92
all 47801
imp 47802 92
* 1307 1063
s 47804
* 47805 151
s 47806
= 47732 47807
imp 47808 92
all 47809
imp 47810 92
* 47807 8
= 47732 47812
imp 47813 92
all 47814
imp 47815 92
imp 47811 47816
= 47748 20
imp 47818 92
all 47819
imp 47820 92
= 47748 72
imp 47822 92
all 47823
imp 47824 92
imp 47821 47825
all 47826
spec 882 21585 5550
spec 47827 47533 47828
spec 47817 47746 47829
* 24827 0
= 47831 47807
imp 47832 92
all 47833
imp 47834 92
imp 18317 47835
spec 47836 8 5550
mp 1055 47837 5550
mp 47803 47830 47838
mp 47731 47799 47839
intro 47840
intro 47841
gen 47842
gen 47843
mp 47610 47727 47844
intro 47845
mp 47613 47619 47846
intro 47847
mp 47581 5550 47848
intro 47849
gen 47850
mp 47541 47564 47851
intro 47852
dne 47853
intro 47854
intro 47855
intro 47856
gen 47857
gen 47858
gen 47859
gen 47860
mp 1096 47530 47861
intro 47862
mp 1008 5550 5550
intro 47864
intro 47865
mp 1016 5550 47866
intro 47867
dne 47868
mp 1008 5550 47869
mp 1014 5550 5550
intro 47871
intro 47872
mp 1016 5550 47873
intro 47874
dne 47875
= 20353 5592
imp 47877 92
all 47878
imp 47879 92
= 47190 20
imp 47881 92
all 47882
+ 5608 151
= 2187 47884
imp 47885 92
all 47886
imp 47887 92
* 11 5586
+ 47889 136
= 20353 47890
spec 47886 11 5550
* 21 5603
+ 47893 151
= 19262 47894
* 8 5586
+ 47896 136
subst 14762 1056 47897 5550 22508
* 20 5603
+ 47899 151
+ 47900 0
= 47901 47894
* 5603 8
= 0 47903
refl 47190
law 47905
subst 47904 47190 20 5550 47906
subst 668 20 47190 47907 10336
+ 47900 47903
= 47909 0
* 0 17501
+ 828 136
+ 40961 47912
+ 8 47913
+ 10622 47914
+ 47911 47915
+ 0 47916
= 0 47894
= 47894 0
+ 40961 828
+ 8 47920
+ 10622 47921
+ 47911 47922
+ 0 47923
+ 47924 136
+ 40980 18855
+ 20 47926
+ 1355 47927
+ 42104 47928
+ 8 47929
+ 47930 151
= 47931 0
+ 47923 136
+ 0 47933
+ 47929 151
+ 8 47935
= 47936 11
= 47935 0
+ 47922 136
+ 47911 47939
+ 47928 151
+ 42104 47941
+ 42104 0
= 47942 47943
= 47941 0
+ 47921 136
+ 10622 47946
+ 47927 151
+ 1355 47948
+ 1355 0
= 47949 47950
= 47948 0
+ 47920 136
+ 8 47953
+ 47926 151
+ 20 47955
= 47956 28
+ 47926 0
+ 18855 0
+ 40980 47959
= 47958 47960
+ 41109 8
+ 47962 0
+ 41109 11
= 47963 47964
all 47965
spec 26 40961 5550
spec 47966 828 47967
spec 47961 136 47968
refl 47954
law 47970
subst 47957 47953 47913 47969 47971
+ 47927 0
+ 20 47958
= 47973 47974
spec 16163 47920 16164
spec 47975 136 47976
subst 47952 47954 47914 47972 47977
refl 47947
law 47979
subst 47951 47946 47914 47978 47980
+ 47928 0
+ 1355 47973
= 47982 47983
+ 18991 8
+ 47985 0
+ 18991 11
= 47986 47987
all 47988
spec 26 10622 5550
spec 47989 47921 47990
spec 47984 136 47991
subst 47945 47947 47915 47981 47992
refl 47940
law 47994
subst 47944 47939 47915 47993 47995
+ 47929 0
+ 42104 47982
= 47997 47998
+ 42110 8
+ 48000 0
+ 42110 11
= 48001 48002
all 48003
spec 26 47911 5550
spec 48004 47922 48005
spec 47999 136 48006
subst 47938 47940 47916 47996 48007
refl 47934
law 48009
subst 47937 47933 47916 48008 48010
+ 47930 0
+ 8 47997
= 48012 48013
spec 25 47923 22040
spec 48014 136 48015
subst 47932 47934 47917 48011 48016
= 47894 12259
= 47893 0
+ 17501 733
+ 54 48020
* 16 48021
+ 17561 1056
+ 54 48023
* 19671 48024
= 48025 0
+ 47911 10622
+ 0 48027
+ 48028 47921
+ 42104 1355
+ 8 48030
+ 48031 47927
= 48032 0
+ 48027 47921
+ 0 48034
+ 48030 47927
+ 8 48036
= 48037 11
+ 48030 0
+ 42104 47950
= 48039 48040
spec 48004 10622 48005
spec 48041 47921 48042
refl 48035
law 48044
subst 48038 48034 47923 48043 48045
+ 48031 0
+ 8 48039
= 48047 48048
spec 25 48027 22040
spec 48049 47921 48050
subst 48033 48035 47924 48046 48051
* 0 48021
* 8 48021
+ 48053 48054
* 8 48024
* 20 48024
+ 48056 48057
= 48058 0
+ 48028 48054
+ 48031 48057
= 48061 48047
= 48057 0
* 8 48020
+ 3394 48064
* 20 48023
+ 12234 48066
= 48067 0
+ 8 48064
+ 20 48066
= 48070 28
+ 17561 0
* 20 48072
+ 40980 73
= 48073 48074
spec 34911 17501 34912
spec 48075 733 48076
refl 48069
law 48078
subst 48071 48064 47920 48077 48079
+ 0 48066
= 48067 48081
refl 48065
law 48083
subst 48082 3394 8 34904 48084
subst 48068 48069 47921 48080 48085
spec 34910 48020 34913
subst 48063 48065 47921 48086 48087
refl 48060
law 48089
subst 48062 48054 47921 48088 48090
+ 0 48057
= 48058 48092
= 48056 0
* 0 48020
+ 55 48095
* 8 48023
+ 3394 48097
= 48098 0
+ 0 48095
+ 8 48097
= 48101 11
* 8 48072
+ 42104 62
= 48103 48104
spec 76 17501 10684
spec 48105 733 48106
refl 48100
law 48108
subst 48102 48095 48027 48107 48109
+ 0 48097
= 48098 48111
refl 48096
law 48113
subst 48112 55 0 10692 48114
subst 48099 48100 48028 48110 48115
spec 10699 48020 10700
subst 48094 48096 48028 48116 48117
refl 48055
law 48119
subst 48093 48053 48028 48118 48120
subst 48059 48060 48029 48091 48121
* 19671 0
+ 62 73
= 48123 48124
spec 82 8 34704
spec 48125 48021 48126
subst 48026 48055 48029 48122 48127
subst 48026 48029 47924 48052 48128
* 16 5586
* 19671 5603
= 48131 48123
= 5603 0
+ 48020 54
+ 48023 54
= 48135 0
+ 17501 11130
+ 17561 255
+ 54 48072
= 48138 48139
+ 40982 11
+ 40982 0
+ 8 48142
= 48141 48143
all 48144
spec 37 17501 5550
spec 48145 54 48146
spec 48140 733 48147
+ 17501 11156
+ 17561 3213
= 48150 48072
refl 48149
law 48152
subst 48151 11156 11130 32853 48153
+ 48023 0
+ 17561 1889
= 48155 48156
+ 40982 8
+ 48158 0
= 48159 48141
all 48160
spec 26 17501 5550
spec 48161 733 48162
spec 48157 54 48163
subst 48136 48149 48137 48154 48164
subst 48136 48137 48021 48148 48165
s 48020
= 0 48135
+ 48020 1
s 48169
+ 48023 1
s 48171
= 48172 217
add0 48020
law 48174
refl 48170
law 48176
subst 48173 48169 48020 48175 48177
addS 48020 1
law 48179
subst 48136 48170 48167 48178 48180
refl 48134
law 48182
subst 48168 48134 48167 48181 48183
= 5603 217
= 5602 0
* 11128 733
* 11130 1056
= 48188 0
+ 733 17501
spec 19334 17501 19335
+ 5707 17501
+ 9230 17561
+ 0 17561
= 48193 48194
spec 59 733 5550
refl 48192
law 48197
subst 48195 5707 733 48196 48198
= 42061 42063
spec 12314 151 12315
spec 48200 733 48201
subst 48189 48192 48190 48199 48202
subst 48189 48190 48020 48191 48203
= 5602 18879
refl 5585
law 48206
subst 48205 447 11128 11175 48207
subst 48186 48187 48020 48204 48208
refl 5586
law 48210
subst 48185 5585 48020 48209 48211
subst 48133 48167 48134 48184 48212
subst 48133 48134 48021 48166 48213
refl 48130
law 48215
subst 48132 5586 48021 48214 48216
= 47893 5608
refl 47889
law 48219
subst 48218 11 16 19693 48220
subst 48019 48130 48022 48217 48221
subst 48019 48022 47924 48129 48222
refl 47890
law 48224
subst 48018 47889 47924 48223 48225
subst 47919 47925 47917 48017 48226
subst 47918 47890 47917 48227 48225
+ 47914 48028
+ 18855 151
+ 40980 48230
+ 20 48231
+ 48232 48031
= 48233 0
+ 10622 47913
+ 47911 48235
+ 0 48236
+ 8 48237
+ 1355 48231
+ 42104 48239
+ 8 48240
+ 20 48241
= 48242 0
+ 8 48236
+ 0 48244
+ 20 48240
+ 8 48246
= 48247 11
= 48246 0
+ 8 48235
+ 47911 48250
+ 20 48239
+ 42104 48252
= 48253 47943
+ 20 47950
+ 1355 28
= 48255 48256
spec 16149 10622 16150
spec 48257 47913 48258
refl 48251
law 48260
subst 48254 48250 47915 48259 48261
+ 20 47943
+ 42104 28
= 48263 48264
spec 16149 47911 16150
spec 48265 48235 48266
subst 48249 48251 47916 48262 48267
refl 48245
law 48269
subst 48248 48244 47916 48268 48270
spec 16149 0 16150
spec 35 48236 48272
subst 48243 48245 47917 48271 48273
+ 47913 48028
+ 8 48275
+ 48231 48031
+ 20 48277
= 48278 28
= 48277 0
+ 10622 47912
+ 47911 48281
+ 0 48282
+ 40961 48283
+ 1355 48230
+ 42104 48285
+ 8 48286
+ 40980 48287
= 48288 0
+ 40961 48282
+ 0 48290
+ 40980 48286
+ 8 48292
= 48293 11
= 48292 0
+ 40961 48281
+ 47911 48296
+ 40980 48285
+ 42104 48298
= 48299 47943
+ 40980 47950
+ 40980 0
+ 1355 48302
= 48301 48303
+ 41109 0
+ 8 48305
= 47964 48306
all 48307
spec 37 40961 5550
spec 48308 10622 48309
spec 48304 47912 48310
refl 48297
law 48312
subst 48300 48296 48235 48311 48313
+ 40980 47943
+ 42104 48302
= 48315 48316
spec 48308 47911 48309
spec 48317 48281 48318
subst 48295 48297 48236 48314 48319
refl 48291
law 48321
subst 48294 48290 48236 48320 48322
+ 40980 11
+ 8 48302
= 48324 48325
spec 48308 0 48309
spec 48326 48282 48327
subst 48289 48291 48237 48323 48328
+ 47912 48028
+ 40961 48330
+ 48230 48031
+ 40980 48332
= 48333 48302
= 48332 0
+ 10622 136
+ 47911 48336
+ 0 48337
+ 828 48338
+ 1355 151
+ 42104 48340
+ 8 48341
+ 18855 48342
= 48343 0
+ 828 48337
+ 0 48345
+ 18855 48341
+ 8 48347
= 48348 11
= 48347 0
+ 828 48336
+ 47911 48351
+ 18855 48340
+ 42104 48353
= 48354 47943
+ 18855 47950
+ 1355 47959
= 48356 48357
+ 18921 11
+ 8 40535
= 48359 48360
all 48361
spec 37 828 5550
spec 48362 10622 48363
spec 48358 136 48364
refl 48352
law 48366
subst 48355 48351 48281 48365 48367
+ 18855 47943
+ 42104 47959
= 48369 48370
spec 48362 47911 48363
spec 48371 48336 48372
subst 48350 48352 48282 48368 48373
refl 48346
law 48375
subst 48349 48345 48282 48374 48376
+ 18855 11
+ 8 47959
= 48378 48379
spec 48362 0 48363
spec 48380 48337 48381
subst 48344 48346 48283 48377 48382
+ 136 48028
+ 828 48384
+ 151 48031
+ 18855 48386
= 48387 47959
= 48386 0
+ 136 48027
+ 0 48390
+ 151 48030
+ 8 48392
= 48393 11
= 48392 0
+ 136 10622
+ 47911 48396
+ 151 1355
+ 42104 48398
= 48399 47943
spec 12260 10622 12261
refl 48397
law 48402
subst 48400 48396 48336 48401 48403
+ 151 47943
+ 42104 152
= 48405 48406
spec 16211 47911 16212
spec 48407 10622 48408
subst 48395 48397 48337 48404 48409
refl 48391
law 48411
subst 48394 48390 48337 48410 48412
spec 16211 0 16212
spec 16327 48027 48414
subst 48389 48391 48338 48413 48415
refl 48385
law 48417
subst 48388 48384 48338 48416 48418
+ 48230 0
+ 18855 152
= 48420 48421
+ 18921 8
+ 48423 0
= 48424 48359
all 48425
spec 26 828 5550
spec 48426 136 48427
spec 48422 48028 48428
subst 48335 48385 48339 48419 48429
subst 48335 48339 48283 48383 48430
refl 48331
law 48432
subst 48334 48330 48283 48431 48433
+ 48231 0
+ 40980 48420
= 48435 48436
spec 47966 47912 47967
spec 48437 48028 48438
subst 48280 48331 48284 48434 48439
subst 48280 48284 48237 48329 48440
refl 48276
law 48442
subst 48279 48275 48237 48441 48443
+ 48232 0
+ 20 48435
= 48445 48446
spec 16163 47913 16164
spec 48447 48028 48448
subst 48234 48276 48238 48444 48449
subst 48234 48238 47917 48274 48450
+ 47914 47190
+ 48232 47903
= 48453 48445
= 47903 0
* 48021 0
* 48024 8
= 48457 0
* 48020 0
+ 58 48459
* 48023 8
+ 809 48461
= 48462 0
+ 0 48459
+ 8 48461
= 48465 11
= 48461 0
+ 17735 4536
* 17561 8
+ 48469 17573
= 48470 0
+ 47911 4536
+ 42104 17573
= 48473 47943
refl 48472
law 48475
subst 48474 4536 10622 41480 48476
= 48470 19966
= 48469 0
* 151 10622
* 733 1355
= 48481 0
* 10521 733
* 828 0
* 8 4536
= 48484 48485
spec 88 151 10574
spec 48486 733 48487
* 4568 733
* 4534 1056
= 48490 18879
refl 48489
law 48492
subst 48491 4568 10521 16279 48493
= 0 48490
spec 20286 0 20287
spec 12548 733 48496
subst 48495 48489 48480 48497 48493
subst 48482 48489 48483 48494 48498
subst 48482 48483 47911 48488 48499
* 733 17573
= 48501 4536
refl 17736
law 48503
subst 48502 4536 10622 41480 48504
spec 42270 0 42271
subst 48479 17736 48480 48505 48506
subst 48479 48480 47911 48500 48507
refl 48468
law 48509
subst 48478 17735 47911 48508 48510
subst 48471 48472 48027 48477 48511
* 48023 0
+ 42268 7703
= 48513 48514
* 48158 0
+ 42294 62
= 48516 48517
all 48518
spec 83 17501 5550
spec 48519 733 48520
spec 48515 0 48521
subst 48467 48468 48027 48512 48522
refl 48464
law 48524
subst 48466 48459 48027 48523 48525
+ 0 48461
= 48462 48527
refl 48460
law 48529
subst 48528 58 0 16306 48530
subst 48463 48464 48028 48526 48531
* 48024 0
+ 58 48513
= 48533 48534
spec 12314 48020 12315
spec 48535 0 48536
subst 48458 48460 48028 48532 48537
= 47903 67
subst 48539 5586 48021 48214 47906
subst 48455 48456 48028 48538 48540
refl 48452
law 48542
subst 48454 47190 48028 48541 48543
+ 0 47903
= 47909 48545
= 47900 0
= 47900 12259
= 47899 0
= 47899 73
refl 47896
law 48551
subst 48550 5586 48021 48214 48552
subst 48549 48054 47921 48088 48553
refl 47897
law 48555
subst 48548 47896 47921 48554 48556
subst 48547 47946 47914 47978 48557
+ 47897 47190
refl 48559
law 48560
subst 48546 47897 47914 48558 48561
subst 47910 48452 48229 48544 48562
subst 47910 48229 47917 48451 48563
subst 47910 47917 47890 48228 48564
subst 47902 47190 20 47908 48565
subst 47895 47897 1056 47898 48566
mp 47891 47892 48567
intro 48568
mp 47888 5550 48569
intro 48570
gen 48571
mp 47883 5550 48572
intro 48573
dne 48574
mp 47880 5550 48575
intro 48576
gen 48577
mp 1013 47876 48578
intro 48579
dne 48580
mp 1027 47870 48581
intro 48582
intro 48583
intro 48584
gen 48585
gen 48586
gen 48587
gen 48588
gen 48589
mp 1037 47863 48590
intro 48591
* 1184 759
+ 136 48593
= 48594 0
* 20 3707
* 0 48596
+ 8 12227
+ 48597 48598
+ 14406 48599
+ 15158 48600
+ 67 48601
* 8 759
+ 48603 136
* 48604 447
+ 48605 20
= 0 48606
= 48606 0
+ 48597 12227
+ 14406 48609
+ 15158 48610
+ 67 48611
+ 48612 8
* 136 12506
* 8 48614
+ 136 12237
+ 48615 48616
+ 17712 48617
+ 33789 48618
+ 12792 48619
+ 48620 20
= 48621 0
+ 48611 8
+ 67 48623
+ 48619 20
+ 12792 48625
= 48626 32119
= 48625 0
+ 48610 8
+ 15158 48629
+ 48618 20
+ 33789 48631
= 48632 41016
= 48631 0
+ 48609 8
+ 14406 48635
+ 48617 20
+ 17712 48637
+ 17712 0
= 48638 48639
= 48637 0
+ 12227 8
+ 48597 48642
+ 48616 20
+ 48615 48644
+ 48615 0
= 48645 48646
= 48644 0
+ 8 4726
+ 20 48649
+ 136 28
+ 20 137
= 48651 48652
spec 16328 8 16329
spec 48653 4726 48654
+ 20 41646
+ 12237 20
+ 136 48657
= 48658 137
= 32897 12239
spec 18 4726 5550
spec 48660 8 48661
refl 48656
law 48663
subst 48659 41646 48649 48662 48664
+ 48616 0
+ 136 32897
= 48666 48667
spec 16342 4726 16343
spec 48668 8 48669
subst 48648 48656 48650 48665 48670
subst 48648 48650 48598 48655 48671
refl 48643
law 48673
subst 48647 48642 48598 48672 48674
+ 48617 0
+ 48615 48666
= 48676 48677
* 733 733
* 151 48679
* 20 48680
+ 48681 8
+ 48682 0
+ 48681 11
= 48683 48684
all 48685
spec 26 48597 5550
spec 48686 12227 48687
spec 48678 8 48688
subst 48641 48643 48599 48675 48689
refl 48636
law 48691
subst 48640 48635 48599 48690 48692
+ 48618 0
+ 17712 48676
= 48694 48695
* 20 17501
+ 48697 8
+ 48698 0
+ 48697 11
= 48699 48700
all 48701
spec 26 14406 5550
spec 48702 48609 48703
spec 48696 8 48704
subst 48634 48636 48600 48693 48705
refl 48630
law 48707
subst 48633 48629 48600 48706 48708
+ 48619 0
+ 33789 48694
= 48710 48711
spec 41388 48610 41389
spec 48712 8 48713
subst 48628 48630 48601 48709 48714
refl 48624
law 48716
subst 48627 48623 48601 48715 48717
+ 48620 0
+ 12792 48710
= 48719 48720
spec 42521 48611 42522
spec 48721 8 48722
subst 48622 48624 48602 48718 48723
= 48606 45
= 48605 0
+ 14406 20
+ 67 48727
* 48728 12230
+ 17712 136
+ 12792 48730
* 48731 11128
= 48732 0
+ 67 15158
+ 48734 48610
+ 12792 33789
+ 48736 0
+ 12792 41016
= 48737 48738
spec 42521 15158 42522
spec 48739 48610 48740
* 67 12230
* 48727 12230
+ 48742 48743
* 12792 11128
* 48730 11128
+ 48745 48746
= 48747 0
+ 48734 48743
+ 48736 48746
= 48750 48737
= 48746 0
+ 14406 48597
+ 48753 12227
+ 17712 48615
+ 48755 0
+ 17712 48646
= 48756 48757
spec 48702 48597 48703
spec 48758 12227 48759
* 14406 12230
+ 48761 12231
* 17712 11128
+ 48763 12232
= 48764 0
+ 48753 12231
+ 48755 12232
= 48767 48756
refl 48766
law 48769
subst 48768 12231 12227 12255 48770
= 48764 34897
= 48763 0
* 14406 54
* 14406 136
+ 48774 48775
* 17712 54
* 17712 151
+ 48777 48778
= 48779 0
+ 14406 48775
+ 17712 48778
= 48782 48639
= 48778 0
* 4726 136
* 0 48785
* 12237 151
* 8 48787
= 48788 62
spec 12658 136 12659
refl 48786
law 48791
subst 48789 48785 48596 48790 48792
* 17712 0
* 8 12656
= 48794 48795
spec 88 4726 10574
spec 48796 136 48797
subst 48784 48786 48597 48793 48798
refl 48781
law 48800
subst 48783 48775 48597 48799 48801
+ 0 48778
= 48779 48803
spec 56 14406 5550
refl 48776
law 48806
subst 48804 48774 14406 48805 48807
subst 48780 48781 48753 48802 48808
* 17712 255
+ 48777 48794
= 48810 48811
* 48697 11
* 48697 8
* 48697 0
+ 48814 48815
= 48813 48816
all 48817
spec 77 14406 5550
spec 48818 54 48819
spec 48812 136 48820
subst 48773 48776 48753 48809 48821
refl 48762
law 48823
subst 48772 48761 48753 48822 48824
subst 48765 48766 48754 48771 48825
* 48730 0
+ 48794 670
= 48827 48828
* 48698 0
+ 48815 62
= 48830 48831
all 48832
spec 83 14406 5550
spec 48833 20 48834
spec 48829 12230 48835
subst 48752 48762 48754 48826 48836
subst 48752 48754 48610 48760 48837
refl 48749
law 48839
subst 48751 48743 48610 48838 48840
+ 0 48746
= 48747 48842
= 48745 0
* 67 54
+ 48845 15177
* 12792 54
+ 48847 33792
= 48848 0
+ 67 15177
+ 12792 33792
= 48851 32119
refl 48850
law 48853
subst 48852 15177 15158 15178 48854
+ 0 33792
= 48848 48856
spec 56 67 5550
refl 48846
law 48859
subst 48857 48845 67 48858 48860
subst 48849 48850 48734 48855 48861
* 12792 255
+ 48847 14332
= 48863 48864
spec 42484 54 42485
spec 48865 136 48866
subst 48844 48846 48734 48862 48867
refl 48744
law 48869
subst 48843 48742 48734 48868 48870
subst 48748 48749 48735 48841 48871
* 48731 0
+ 14332 48827
= 48873 48874
spec 41650 48727 41651
spec 48875 12230 48876
subst 48733 48744 48735 48872 48877
subst 48733 48735 48612 48741 48878
* 48728 261
* 48731 447
= 48881 48873
refl 48880
law 48883
subst 48882 261 12230 12279 48884
= 48605 34810
= 48604 0
+ 67 14406
+ 48888 20
+ 12792 17712
+ 48890 0
+ 12792 48639
= 48891 48892
spec 42521 14406 42522
spec 48893 20 48894
= 48604 19262
= 48603 0
* 0 48649
* 8 28
+ 12792 62
= 48899 48900
spec 76 8 10684
spec 48901 4726 48902
= 48603 62
= 759 0
= 759 45
refl 993
law 48907
subst 48906 640 4726 12296 48908
subst 48905 41646 48649 48662 48909
refl 996
law 48911
subst 48904 993 48649 48910 48912
subst 48897 48898 48888 48903 48913
refl 997
law 48915
subst 48896 996 48888 48914 48916
subst 48887 48889 48728 48895 48917
refl 998
law 48919
subst 48886 997 48728 48918 48920
subst 48726 48880 48729 48885 48921
subst 48726 48729 48612 48879 48922
refl 999
law 48924
subst 48725 998 48612 48923 48925
subst 48608 48613 48602 48724 48926
subst 48607 999 48602 48927 48925
+ 48597 48649
+ 14406 48929
+ 15158 48930
+ 67 48931
+ 20 48932
+ 20 12237
+ 48615 48934
+ 17712 48935
+ 33789 48936
+ 12792 48937
+ 136 48938
= 48939 0
+ 20 48931
+ 67 48941
+ 136 48937
+ 12792 48943
= 48944 32119
= 48943 0
+ 20 48930
+ 15158 48947
+ 136 48936
+ 33789 48949
= 48950 41016
= 48949 0
+ 20 48929
+ 14406 48953
+ 136 48935
+ 17712 48955
= 48956 48639
= 48955 0
+ 48597 48650
+ 136 48934
+ 48615 48960
= 48961 48646
refl 48959
law 48963
subst 48962 48650 48598 48655 48964
+ 136 48646
+ 48615 137
= 48966 48967
spec 16328 48597 16329
spec 48968 48649 48969
subst 48958 48959 48599 48965 48970
refl 48954
law 48972
subst 48957 48953 48599 48971 48973
+ 136 48639
+ 17712 137
= 48975 48976
spec 16328 14406 16329
spec 48977 48929 48978
subst 48952 48954 48600 48974 48979
refl 48948
law 48981
subst 48951 48947 48600 48980 48982
+ 136 41016
+ 33789 137
= 48984 48985
spec 16328 15158 16329
spec 48986 48930 48987
subst 48946 48948 48601 48983 48988
refl 48942
law 48990
subst 48945 48941 48601 48989 48991
+ 136 32119
+ 12792 137
= 48993 48994
spec 16328 67 16329
spec 48995 48931 48996
subst 48940 48942 48602 48992 48997
= 48594 137
= 48593 0
+ 0 1475
+ 54 49001
* 49002 48649
+ 8 12526
+ 54 49004
* 49005 48934
= 49006 0
+ 15158 48753
+ 67 49008
+ 48649 49009
+ 33789 48755
+ 12792 49011
+ 48934 49012
= 49013 0
+ 48597 4726
+ 14406 49015
+ 15158 49016
+ 67 49017
+ 8 49018
+ 48615 12237
+ 17712 49020
+ 33789 49021
+ 12792 49022
+ 20 49023
= 49024 0
+ 8 49017
+ 67 49026
+ 20 49022
+ 12792 49028
= 49029 32119
= 49028 0
+ 8 49016
+ 15158 49032
+ 20 49021
+ 33789 49034
= 49035 41016
= 49034 0
+ 8 49015
+ 14406 49038
+ 20 49020
+ 17712 49040
= 49041 48639
+ 20 48646
+ 48615 28
= 49043 49044
spec 16149 48597 16150
spec 49045 4726 49046
refl 49039
law 49048
subst 49042 49038 48929 49047 49049
+ 20 48639
+ 17712 28
= 49051 49052
spec 16149 14406 16150
spec 49053 49015 49054
subst 49037 49039 48930 49050 49055
refl 49033
law 49057
subst 49036 49032 48930 49056 49058
+ 20 41016
+ 33789 28
= 49060 49061
spec 16149 15158 16150
spec 49062 49016 49063
subst 49031 49033 48931 49059 49064
refl 49027
law 49066
subst 49030 49026 48931 49065 49067
+ 20 32119
+ 12792 28
= 49069 49070
spec 16149 67 16150
spec 49071 49017 49072
subst 49025 49027 48932 49068 49073
+ 4726 49009
+ 8 49075
+ 12237 49012
+ 20 49077
= 49078 28
= 49077 0
+ 4726 49008
+ 67 49081
+ 12237 49011
+ 12792 49083
= 49084 32119
= 49083 0
+ 4726 48753
+ 15158 49087
+ 12237 48755
+ 33789 49089
= 49090 41016
= 49089 0
+ 4726 48597
+ 14406 49093
+ 12237 48615
+ 17712 49095
= 49096 48639
spec 48660 48597 48661
refl 49094
law 49099
subst 49097 49093 49015 49098 49100
+ 12237 48639
+ 17712 32897
= 49102 49103
+ 17501 11
+ 17501 0
+ 8 49106
= 49105 49107
all 49108
spec 37 4726 5550
spec 49109 14406 49110
spec 49104 48597 49111
subst 49092 49094 49016 49101 49112
refl 49088
law 49114
subst 49091 49087 49016 49113 49115
+ 12237 41016
+ 33789 32897
= 49117 49118
spec 49109 15158 49110
spec 49119 48753 49120
subst 49086 49088 49017 49116 49121
refl 49082
law 49123
subst 49085 49081 49017 49122 49124
+ 12237 32119
+ 12792 32897
= 49126 49127
spec 49109 67 49110
spec 49128 49008 49129
subst 49080 49082 49018 49125 49130
refl 49076
law 49132
subst 49079 49075 49018 49131 49133
+ 48934 0
+ 20 32897
= 49135 49136
spec 16163 4726 16164
spec 49137 49009 49138
subst 49014 49076 49019 49134 49139
subst 49014 49019 48932 49074 49140
* 54 48649
* 49001 48649
+ 49142 49143
* 54 48934
* 49004 48934
+ 49145 49146
= 49147 0
+ 48649 49143
+ 48934 49146
= 49150 49135
= 49146 0
+ 15158 48597
+ 48888 49153
+ 33789 48615
+ 48890 49155
= 49156 0
+ 14406 49153
+ 67 49158
+ 17712 49155
+ 12792 49160
= 49161 32119
+ 17712 41016
+ 33789 48639
= 49163 49164
+ 48697 0
+ 8 49166
= 48700 49167
all 49168
spec 37 14406 5550
spec 49169 15158 49170
spec 49165 48597 49171
refl 49159
law 49173
subst 49162 49158 49008 49172 49174
spec 48893 49153 48894
subst 49157 49159 49009 49175 49176
* 1475 48649
+ 48898 49178
* 8 48934
* 12526 48934
+ 49180 49181
= 49182 0
+ 48888 49178
+ 48890 49181
= 49185 48891
= 49181 0
* 1475 4726
+ 15161 49188
* 12526 12237
+ 15162 49190
= 49191 0
+ 15158 49188
+ 33789 49190
= 49194 41016
= 49190 0
* 0 12794
* 151 12237
* 8 49198
= 49199 62
= 49198 0
* 758 151
= 49202 10521
refl 12779
law 49204
subst 49203 640 4726 12296 49205
= 0 49202
* 151 670
= 17774 49208
spec 12549 20 12550
spec 49209 136 49210
subst 49207 12779 12794 49211 49205
subst 49201 12779 48785 49206 49212
subst 49201 48785 48596 48790 49213
refl 49197
law 49215
subst 49200 12794 48596 49214 49216
spec 12532 4726 12533
subst 49196 49197 48597 49217 49218
refl 49193
law 49220
subst 49195 49188 48597 49219 49221
+ 0 49190
= 49191 49223
refl 49189
law 49225
subst 49224 15161 15158 15170 49226
subst 49192 49193 49153 49222 49227
* 12526 28
+ 15162 12530
= 49229 49230
* 4716 11
* 4716 8
+ 49233 33815
= 49232 49234
all 49235
spec 77 1475 5550
spec 49236 8 49237
spec 49231 4726 49238
subst 49187 49189 49153 49228 49239
refl 49184
law 49241
subst 49186 49178 49153 49240 49242
+ 0 49181
= 49182 49244
refl 49179
law 49246
subst 49245 48898 48888 48903 49247
subst 49183 49184 49154 49243 49248
* 49004 0
+ 62 12530
= 49250 49251
spec 82 1475 34704
spec 49252 48649 49253
subst 49152 49179 49154 49249 49254
subst 49152 49154 49009 49177 49255
refl 49149
law 49257
subst 49151 49143 49009 49256 49258
+ 0 49146
= 49147 49260
= 49145 0
* 54 4726
+ 809 49263
* 54 12237
+ 4035 49265
= 49266 0
+ 8 49263
+ 20 49265
= 49269 28
spec 59 4726 5550
refl 49268
law 49272
subst 49270 49263 4726 49271 49273
+ 0 49265
= 49266 49275
refl 49264
law 49277
subst 49276 809 8 41712 49278
subst 49267 49268 48649 49274 49279
* 54 28
+ 4035 58
= 49281 49282
spec 24201 8 24202
spec 49283 4726 49284
subst 49262 49264 48649 49280 49285
refl 49144
law 49287
subst 49261 49142 48649 49286 49288
subst 49148 49149 49010 49259 49289
* 49005 0
+ 58 49250
= 49291 49292
spec 12314 49001 12315
spec 49293 48649 49294
subst 49007 49144 49010 49290 49295
subst 49007 49010 48932 49141 49296
* 49002 993
* 49005 759
= 49299 49291
refl 49298
law 49301
subst 49300 993 48649 48910 49302
* 0 759
= 48593 49304
= 1184 0
+ 49001 54
+ 49004 54
= 49308 0
+ 54 1475
+ 0 49310
spec 21973 1475 21975
+ 1475 54
+ 0 49313
+ 12526 54
+ 8 49315
= 49316 11
+ 12526 0
+ 0 12526
= 49318 49319
spec 18 1475 5550
spec 49320 54 49321
refl 49314
law 49323
subst 49317 49313 49310 49322 49324
+ 49004 0
+ 8 49318
= 49326 49327
spec 25 1475 22040
spec 49328 54 49329
subst 49309 49314 49311 49325 49330
subst 49309 49311 49002 49312 49331
s 49001
= 0 49308
+ 49001 1
s 49335
+ 49004 1
s 49337
= 49338 217
add0 49001
law 49340
refl 49336
law 49342
subst 49339 49335 49001 49341 49343
addS 49001 1
law 49345
subst 49309 49336 49333 49344 49346
refl 49307
law 49348
subst 49334 49307 49333 49347 49349
= 1184 217
= 739 0
* 12230 0
* 11128 8
= 49354 0
+ 58 670
+ 809 768
= 49357 0
+ 0 670
+ 8 768
= 49360 11
refl 49359
law 49362
subst 49361 670 1475 12538 49363
+ 0 768
= 49357 49365
refl 49356
law 49367
subst 49366 58 0 16306 49368
subst 49358 49359 49001 49364 49369
spec 12309 0 12316
subst 49355 49356 49001 49370 49371
= 739 67
refl 266
law 49374
subst 49373 261 12230 12279 49375
subst 49352 49353 49001 49372 49376
refl 992
law 49378
subst 49351 266 49001 49377 49379
subst 49306 49333 49307 49350 49380
subst 49306 49307 49002 49332 49381
refl 994
law 49383
subst 49305 992 49002 49382 49384
subst 49000 49298 49003 49303 49385
subst 49000 49003 48932 49297 49386
refl 995
law 49388
subst 48999 994 48932 49387 49389
subst 48595 48933 48602 48998 49390
subst 48595 48602 999 48928 49391
gen 49392
gen 49393
gen 49394
gen 49395
mp 1004 48592 49396
intro 49397
imp 615 47537
all 49399
imp 49400 92
all 49401
imp 49402 92
imp 228 49403
all 49404
spec 49404 0 5550
mp 110 49406 16924
intro 49407
imp 265 47537
all 49409
imp 49410 92
all 49411
imp 49412 92
imp 351 49413
imp 49404 49414
all 49415
imp 2015 982
all 49417
imp 49418 92
all 49419
imp 49420 92
imp 115 49421
ind 49404
* 9 136
s 49424
* 49425 0
* 281 1
s 49427
= 49426 49428
imp 49429 92
all 49430
imp 49431 92
imp 2015 49432
all 49433
spec 49419 1 5550
mp 49434 49435 16858
intro 49436
intro 49437
mp 49422 49423 49438
spec 47153 8 47154
mp 126 49440 47156
mp 351 49441 5550
mp 228 5550 49442
* 5603 20
s 49444
= 47547 49445
imp 49446 92
all 49447
imp 49448 92
imp 12103 49449
all 49450
imp 49451 92
all 49452
imp 49453 92
* 940 8
= 49455 47696
imp 49456 92
all 49457
imp 49458 92
imp 49459 92
all 49460
* 1058 8
= 49462 47707
imp 49463 92
all 49464
imp 49465 92
imp 49466 92
all 49467
imp 49468 92
imp 639 49469
imp 9325 49470
imp 46726 49471
imp 6374 49472
imp 9664 6339
imp 511 49474
all 49475
* 1203 8
s 47732
= 49477 49478
imp 49479 92
all 49480
imp 49481 92
imp 49482 92
all 49483
imp 49484 92
imp 351 49485
imp 9348 49486
imp 49476 49487
imp 6220 49488
all 49489
imp 924 6408
imp 511 49491
all 49492
* 1236 8
* 5753 0
s 49495
= 49494 49496
imp 49497 92
all 49498
imp 49499 92
imp 49500 92
all 49501
imp 49502 92
imp 351 49503
imp 935 49504
imp 49493 49505
imp 6532 49506
all 49507
all 49508
spec 956 136 5550
spec 49509 20 49510
spec 49490 20 49511
spec 49473 8 49512
mp 920 49513 5550
mp 931 49514 5550
mp 5650 49515 9031
mp 1258 49516 5550
= 10 734
imp 49518 92
all 49519
imp 49520 92
* 47805 20
s 49522
= 47831 49523
imp 49524 92
all 49525
imp 49526 92
imp 49521 49527
all 49528
imp 49529 92
all 49530
imp 49531 92
* 26813 0
* 46956 20
s 49534
= 49533 49535
imp 49536 92
all 49537
imp 49538 92
imp 26832 49539
all 49540
imp 49541 92
all 49542
imp 49543 92
* 151 49523
+ 49545 20
* 47805 49546
s 49547
= 47831 49548
imp 49549 92
all 49550
imp 49551 92
imp 49521 49552
all 49553
* 20 47696
+ 49555 0
spec 49542 49556 5550
* 1236 0
= 49558 8
imp 49559 92
all 49560
imp 49561 92
s 47903
* 47595 49563
* 136 49563
+ 49565 8
* 5603 49566
s 49567
= 0 49548
* 47805 0
s 49570
* 151 49571
+ 49572 0
* 47805 49573
s 49574
* 47807 49571
= 49575 49576
* 46956 0
s 49578
* 8 49579
+ 49580 0
* 46956 49581
s 49582
* 46956 8
s 49584
* 49585 49579
= 49583 49586
all 49587
spec 967 5603 5550
spec 49588 136 49589
spec 49577 8 49590
refl 49568
law 49592
subst 49569 49568 49564 49591 49593
imp 9606 92
* 47807 49523
= 47831 49596
imp 49597 92
all 49598
imp 49599 92
* 46956 733
s 49601
= 49558 49602
imp 49603 92
all 49604
imp 49605 92
* 49602 8
= 49558 49607
imp 49608 92
all 49609
imp 49610 92
imp 49606 49611
= 47764 20
imp 49613 92
all 49614
imp 49615 92
= 47764 72
imp 49617 92
all 49618
imp 49619 92
imp 49616 49620
all 49621
* 217 1056
s 49623
spec 882 49624 5550
spec 49622 47595 49625
spec 49612 49563 49626
= 49533 49602
imp 49628 92
all 49629
imp 49630 92
imp 18317 49631
spec 49632 0 5550
spec 233 151 12106
spec 607 151 12104
mp 49521 49635 5550
mp 9635 49634 49636
mp 49595 49637 5550
mp 767 49633 49638
mp 47835 49627 49639
mp 49600 5550 49640
intro 49641
* 46956 136
s 49643
* 49602 49644
= 49533 49645
imp 49646 92
all 49647
imp 49648 92
subst 425 0 151 5550 10059
* 10380 0
= 49651 8
imp 49652 92
all 49653
imp 49654 92
* 49563 47595
= 0 49596
* 47807 0
* 0 47807
= 49658 49659
spec 69 47595 5550
spec 49660 49563 49661
refl 49564
law 49663
subst 49657 49564 49656 49662 49664
* 4128 0
= 49666 49523
imp 49667 92
all 49668
imp 49669 92
= 49651 49644
imp 49671 92
all 49672
imp 49673 92
* 49644 8
= 49651 49675
imp 49676 92
all 49677
imp 49678 92
imp 49674 49679
* 5323 0
= 49681 20
imp 49682 92
all 49683
imp 49684 92
= 49681 72
imp 49686 92
all 49687
imp 49688 92
imp 49685 49689
all 49690
spec 882 46145 5550
spec 49691 49563 49692
spec 49680 47595 49693
* 46145 20
= 49695 49563
spec 49668 20 5550
mp 49696 49697 5550
intro 49698
mp 49670 49694 49699
subst 49655 49656 49564 49665 49700
subst 49649 151 0 49650 49701
mp 49600 5550 49702
intro 49703
mp 49595 49642 49704
intro 49705
dne 49706
subst 49562 49564 49568 49594 49707
intro 49708
gen 49709
mp 49554 49557 49710
intro 49711
mp 49544 5550 49712
intro 49713
gen 49714
mp 49458 5550 49715
intro 49716
dne 49717
mp 49532 5550 49718
intro 49719
gen 49720
mp 49461 49517 49721
intro 49722
dne 49723
mp 49454 5550 49724
intro 49725
gen 49726
mp 49402 49443 49727
intro 49728
dne 49729
intro 49730
intro 49731
gen 49732
mp 49416 49439 49733
mp 49405 49408 49734
intro 49735
intro 49736
gen 49737
gen 49738
mp 991 49398 49739
intro 49740
* 20 22764
+ 49742 8
* 136 49743
s 49744
= 49745 0
+ 13524 12792
+ 14322 49747
+ 54 49748
s 640
* 49750 22764
= 0 49751
= 49751 0
+ 54 12792
+ 54 13524
* 49754 49755
+ 54 4726
+ 54 3362
* 49757 49758
= 49759 0
+ 14322 12792
+ 49755 49761
* 8 48596
+ 49763 4726
+ 49758 49764
= 49765 0
+ 13524 49761
+ 54 49767
+ 3362 49764
+ 54 49769
= 49770 255
+ 49763 0
+ 3362 49772
+ 49763 16277
= 49773 49774
+ 4721 11
+ 8 34881
= 49776 49777
all 49778
spec 37 13524 5550
spec 49779 14322 49780
spec 49775 12792 49781
refl 49768
law 49783
subst 49771 49767 49748 49782 49784
+ 49758 0
+ 54 16277
= 49786 49787
spec 21982 13524 21983
spec 49788 49761 49789
subst 49766 49768 49749 49785 49790
* 54 49755
* 12792 49755
+ 49792 49793
* 54 49758
* 4726 49758
+ 49795 49796
= 49797 0
+ 49755 49793
+ 49758 49796
= 49800 49786
= 49796 0
+ 12792 14322
+ 0 4726
= 32132 49804
spec 18 12792 5550
spec 49805 14322 49806
+ 48847 14324
* 4726 54
+ 49809 14325
= 49810 0
+ 12792 14324
+ 4726 14325
= 49813 32132
refl 49812
law 49815
subst 49814 14324 14322 14377 49816
+ 0 14325
= 49810 49818
spec 56 12792 5550
refl 49808
law 49821
subst 49819 48847 12792 49820 49822
subst 49811 49812 49803 49817 49823
* 4726 255
+ 49809 12797
= 49825 49826
* 12237 11
+ 14568 12656
= 49828 49829
all 49830
spec 77 12792 5550
spec 49831 54 49832
spec 49827 13524 49833
subst 49802 49808 49803 49824 49834
subst 49802 49803 49761 49807 49835
refl 49799
law 49837
subst 49801 49793 49761 49836 49838
+ 0 49796
= 49797 49840
= 49795 0
* 54 13524
+ 340 49843
* 54 3362
+ 340 49845
= 49846 0
+ 54 49843
+ 54 49845
= 49849 255
spec 59 13524 5550
refl 49848
law 49852
subst 49850 49843 13524 49851 49853
+ 0 49845
= 49846 49855
refl 49844
law 49857
subst 49856 340 54 21841 49858
subst 49847 49848 49755 49854 49859
spec 24197 13524 24203
subst 49842 49844 49755 49860 49861
refl 49794
law 49863
subst 49841 49792 49755 49862 49864
subst 49798 49799 49762 49839 49865
* 49757 0
+ 58 12797
= 49867 49868
spec 12314 12792 12315
spec 49869 49755 49870
subst 49760 49794 49762 49866 49871
subst 49760 49762 49749 49791 49872
* 49754 958
* 49757 22764
= 49875 49867
= 22764 0
+ 13524 54
+ 0 3362
= 16277 49879
spec 18 13524 5550
spec 49880 54 49881
s 13524
+ 3362 54
= 0 49884
= 49884 0
+ 13524 1
s 49887
+ 3362 1
s 49889
= 49890 217
add0 13524
law 49892
refl 49888
law 49894
subst 49891 49887 13524 49893 49895
addS 13524 1
law 49897
subst 49886 49888 49883 49896 49898
refl 49878
law 49900
subst 49885 49878 49883 49899 49901
= 22764 217
refl 958
law 49904
subst 49903 73 13524 14362 49905
subst 49877 49883 49878 49902 49906
subst 49877 49878 49755 49882 49907
refl 49874
law 49909
subst 49876 958 49755 49908 49910
* 0 22764
= 49751 49912
= 49750 0
+ 12792 54
spec 49805 54 49806
s 12792
+ 4726 54
= 0 49918
= 49918 0
+ 12792 1
s 49921
+ 4726 1
s 49923
= 49924 217
add0 12792
law 49926
refl 49922
law 49928
subst 49925 49921 12792 49927 49929
addS 12792 1
law 49931
subst 49920 49922 49917 49930 49932
refl 49915
law 49934
subst 49919 49915 49917 49933 49935
= 49750 217
refl 963
law 49938
subst 49937 72 12792 12806 49939
subst 49914 49917 49915 49936 49940
subst 49914 49915 49754 49916 49941
refl 964
law 49943
subst 49913 963 49754 49942 49944
subst 49753 49874 49756 49911 49945
subst 49753 49756 49749 49873 49946
subst 49752 964 49749 49947 49944
+ 49748 54
+ 3362 4726
+ 49763 49950
+ 49951 54
= 49952 0
+ 54 49747
+ 14322 49954
+ 49763 255
+ 54 49772
= 49956 49957
* 20 48614
+ 49959 11
+ 49959 0
+ 8 49961
= 49960 49962
all 49963
spec 37 14322 5550
spec 49964 54 49965
spec 49958 49747 49966
+ 49747 54
+ 14322 49968
+ 49950 54
+ 49763 49970
= 49971 49772
= 49970 0
+ 13524 49754
+ 3362 255
= 49975 49787
spec 49779 54 49780
spec 49976 12792 49977
+ 13524 49915
+ 3362 49918
= 49980 16277
refl 49979
law 49982
subst 49981 49915 49754 49916 49983
+ 49950 0
+ 3362 32132
= 49985 49986
+ 4721 8
+ 49988 0
= 49989 49776
all 49990
spec 26 13524 5550
spec 49991 12792 49992
spec 49987 54 49993
subst 49973 49979 49974 49984 49994
subst 49973 49974 49954 49978 49995
refl 49969
law 49997
subst 49972 49968 49954 49996 49998
+ 49951 0
+ 49763 49985
= 50000 50001
+ 49959 8
+ 50003 0
= 50004 49960
all 50005
spec 26 14322 5550
spec 50006 49747 50007
spec 50002 54 50008
subst 49953 49969 49955 49999 50009
subst 49953 49955 49749 49967 50010
s 49748
= 0 49952
+ 49748 1
s 50014
+ 49951 1
s 50016
= 50017 217
add0 49748
law 50019
refl 50015
law 50021
subst 50018 50014 49748 50020 50022
addS 49748 1
law 50024
subst 49953 50015 50012 50023 50025
refl 49949
law 50027
subst 50013 49949 50012 50026 50028
= 49745 217
= 49744 0
+ 14391 8
+ 0 50032
* 20 50033
+ 14393 20
+ 8 50035
* 136 50036
= 50037 0
* 20 50032
+ 73 50039
* 136 50035
+ 172 50041
= 50042 0
+ 13524 50039
+ 3362 50041
= 50045 16277
= 50041 0
+ 14392 72
+ 14394 640
= 50049 0
+ 14322 72
+ 49763 640
= 50052 49772
refl 50051
law 50054
subst 50053 72 12792 12806 50055
+ 0 640
= 50049 50057
refl 50048
law 50059
subst 50058 14392 14322 14416 50060
subst 50050 50051 49761 50056 50061
+ 14393 0
* 136 50063
+ 14394 670
= 50064 50065
spec 12251 14391 12252
spec 50066 8 50067
subst 50047 50048 49761 50062 50068
refl 50044
law 50070
subst 50046 50039 49761 50069 50071
+ 0 50041
= 50042 50073
refl 50040
law 50075
subst 50074 73 13524 14362 50076
subst 50043 50044 49767 50072 50077
spec 34257 50032 34258
subst 50038 50040 49767 50078 50079
subst 50038 49767 49748 49782 50080
= 49744 670
= 49743 0
+ 50032 0
+ 50035 8
= 50085 0
+ 14391 16
+ 14393 11
+ 8 50063
= 50088 50089
+ 12632 11
+ 12632 0
+ 8 50092
= 50091 50093
all 50094
spec 37 14391 5550
spec 50095 0 50096
spec 50090 8 50097
+ 14391 11
+ 14393 21
= 50100 50063
refl 50099
law 50102
subst 50101 11 16 19693 50103
+ 50035 0
+ 14393 28
= 50105 50106
+ 12632 8
+ 50108 0
= 50109 50091
all 50110
spec 26 14391 5550
spec 50111 8 50112
spec 50107 0 50113
subst 50086 50099 50087 50104 50114
subst 50086 50087 50033 50098 50115
= 49743 16
= 49742 0
* 8 49755
* 20 49758
= 50120 0
+ 8 14391
spec 16219 14391 16220
* 8 13524
+ 3394 50124
* 20 3362
+ 12234 50126
= 50127 0
+ 8 50124
+ 20 50126
= 50130 28
= 50126 0
* 67 20
spec 14334 20 14335
* 62 20
* 72 136
= 50136 1475
refl 50135
law 50138
subst 50137 62 67 13527 50139
= 0 50136
spec 87 20 14344
subst 50141 50135 50124 50142 50139
subst 50132 50135 50133 50140 50143
subst 50132 50133 14391 50134 50144
refl 50129
law 50146
subst 50131 50124 14391 50145 50147
+ 0 50126
= 50127 50149
refl 50125
law 50151
subst 50150 3394 8 34904 50152
subst 50128 50129 50122 50148 50153
spec 34910 13524 34913
subst 50121 50125 50122 50154 50155
subst 50121 50122 50032 50123 50156
= 49742 73
refl 959
law 50159
subst 50158 958 49755 49908 50160
subst 50118 50119 50032 50157 50161
refl 960
law 50163
subst 50117 959 50032 50162 50164
subst 50083 50084 50033 50116 50165
refl 961
law 50167
subst 50082 960 50033 50166 50168
subst 50031 50034 49748 50081 50169
refl 962
law 50171
subst 50030 961 49748 50170 50172
subst 49746 50012 49949 50029 50173
subst 49746 49949 49749 50011 50174
subst 49746 49749 964 49948 50175
gen 50176
gen 50177
gen 50178
mp 968 49741 50179
intro 50180
* 5197 8
* 46145 0
s 50183
= 50182 50184
imp 50185 92
all 50186
imp 50187 92
imp 50188 92
all 50189
imp 50190 92
= 61 733
imp 50192 92
all 50193
spec 46725 217 5550
spec 259 0 5550
mp 259 50195 50196
spec 17893 136 17894
+ 217 8
= 50199 20
spec 613 8 5550
+ 9 20
= 50202 0
+ 54 16
+ 192 8
= 0 50205
= 50205 0
+ 16196 8
= 50208 0
+ 54 21
= 50210 255
refl 21972
law 50212
subst 50211 11 16 19693 50213
+ 16196 0
= 50215 16144
spec 21982 8 21983
spec 50216 0 50217
subst 50209 21972 50204 50214 50218
= 50205 16
refl 10
law 50221
subst 50220 9 12310 16240 50222
subst 50207 21980 50204 50219 50223
subst 50206 10 50204 50224 50222
+ 255 8
spec 21981 8 21984
= 50202 45
refl 50199
law 50229
subst 50228 217 255 22008 50230
subst 50203 50226 50204 50227 50231
subst 50203 50204 10 50225 50232
subst 50203 10 20 5550 50233
mp 50200 50201 50234
intro 50235
mp 615 50198 50236
mp 2486 50237 5550
mp 639 50197 50238
* 11594 8
s 49666
= 50240 50241
imp 50242 92
all 50243
imp 50244 92
imp 50245 92
all 50246
imp 50247 92
* 5197 0
* 5196 5196
* 5196 50250
s 50251
= 50249 50252
imp 50253 92
all 50254
= 255 5196
imp 50256 92
all 50257
imp 50258 92
spec 908 936 5550
spec 39765 733 39766
mp 12982 50261 12992
mp 6220 50262 5550
mp 50259 50260 50263
* 11631 8
s 49651
= 50265 50266
imp 50267 92
all 50268
imp 50269 92
imp 50270 92
all 50271
imp 50272 92
* 447 11593
* 16619 50274
+ 50275 8
* 11594 50276
= 50277 50241
imp 50278 92
all 50279
imp 50280 92
* 261 5196
* 3092 50282
+ 50283 0
spec 50271 50284 5550
* 5197 50284
* 46145 50283
s 50287
= 50286 50288
spec 50279 50283 5550
= 50277 0
* 5197 50283
+ 50292 50249
* 11594 50275
+ 50294 50240
= 50295 0
+ 50292 50252
* 11593 11593
* 11593 50298
s 50299
+ 50294 50300
= 50301 0
* 1057 50283
s 50303
+ 50292 50304
* 5484 50275
s 50306
+ 50294 50307
= 50308 0
+ 5197 1057
* 50310 50283
s 50311
+ 11594 5484
* 50313 50275
s 50314
* 0 50275
s 50316
= 50315 50317
= 0 4128
= 4128 0
+ 261 192
* 50321 1056
s 50322
+ 447 261
* 50324 1063
s 50325
= 50326 0
+ 5196 1057
s 50328
= 0 50313
+ 11594 0
+ 11593 0
s 50332
= 50331 50333
spec 14 5196 5550
spec 50334 1057 50335
refl 50310
law 50337
subst 50330 50310 50329 50336 50338
= 50326 217
* 50324 0
+ 742 266
= 50341 50342
* 23624 0
+ 12220 62
= 50344 50345
all 50346
spec 83 261 5550
spec 50347 192 50348
spec 50343 1056 50349
refl 50323
law 50351
subst 50340 50322 50328 50350 50352
subst 50327 50329 50310 50339 50353
s 18872
= 4128 50355
s 2176
= 0 50324
addS 261 20
law 50359
refl 50321
law 50361
subst 50358 50321 50357 50360 50362
= 734 217
+ 447 136
= 0 50365
refl 2176
law 50367
subst 50366 2176 151 5550 50368
refl 447
law 50370
subst 50364 151 2176 50369 50371
subst 11151 50357 50321 50363 50372
refl 46145
law 50374
subst 50356 447 50321 50373 50375
subst 50320 50323 50310 50354 50376
subst 50319 46145 50310 50377 50375
refl 50312
law 50379
subst 50318 50310 46145 50378 50380
+ 50292 50303
s 50382
+ 50294 50306
s 50384
= 50385 217
= 0 50314
* 50313 0
* 11594 0
* 5484 0
+ 50389 50390
= 50388 50391
+ 11631 8
* 50393 0
* 11631 0
+ 50395 62
= 50394 50396
all 50397
spec 83 5197 5550
spec 50398 1057 50399
spec 50392 50283 50400
refl 50311
law 50402
subst 50387 50311 50382 50401 50403
refl 50383
law 50405
subst 50386 50382 50311 50404 50406
addS 50292 50303
law 50408
subst 50309 50383 50312 50407 50409
subst 50309 50312 50288 50381 50410
+ 50294 217
= 50301 50412
= 0 50306
= 50306 0
* 192 3092
* 1056 50282
* 50416 50417
* 1063 50274
* 0 50419
= 50420 50299
* 261 16619
= 0 50422
= 50422 0
* 261 1603
* 447 12225
= 50426 742
refl 50425
law 50428
subst 50427 1603 1056 5550 50429
+ 14393 3362
+ 12792 50431
+ 8 50432
= 0 50426
= 50426 0
+ 8 12792
* 12230 50436
* 11128 12227
= 50438 0
+ 50436 50431
+ 12227 0
+ 20 32132
= 50441 50442
spec 16163 12792 16164
spec 50443 50431 50444
* 54 50436
* 136 50436
+ 50446 50447
* 54 12227
* 151 12227
+ 50449 50450
= 50451 0
+ 50436 50447
+ 12227 50450
= 50454 50441
= 50450 0
+ 3362 14393
= 34881 34902
spec 18 3362 5550
spec 50458 14393 50459
+ 172 14419
* 151 4726
+ 170 50462
= 50463 0
+ 3362 14419
+ 4721 50462
= 50466 34881
= 50462 0
= 12636 73
refl 14424
law 50470
subst 50469 640 4726 12296 50471
* 3362 20
spec 12685 20 12691
* 170 136
= 50475 1475
refl 14432
law 50477
subst 50476 172 3362 12695 50478
= 0 50475
spec 12701 20 12702
subst 50480 14432 14419 50481 50478
subst 50468 14432 50473 50479 50482
subst 50468 50473 14424 50474 50483
subst 50468 14424 14393 50472 50484
refl 50465
law 50486
subst 50467 14419 14393 50485 50487
+ 0 50462
= 50463 50489
refl 50461
law 50491
subst 50490 172 3362 12695 50492
subst 50464 50465 50457 50488 50493
* 151 28
+ 170 4568
= 50495 50496
spec 30520 8 30521
spec 50497 12792 50498
subst 50456 50461 50457 50494 50499
subst 50456 50457 50431 50460 50500
refl 50453
law 50502
subst 50455 50447 50431 50501 50503
+ 0 50450
= 50451 50505
= 50449 0
* 54 12792
+ 809 50508
+ 4035 49263
= 50510 0
+ 8 50508
+ 20 49263
= 50513 28
spec 59 12792 5550
refl 50512
law 50516
subst 50514 50508 12792 50515 50517
+ 0 49263
= 50510 50519
refl 50509
law 50521
subst 50520 809 8 41712 50522
subst 50511 50512 50436 50518 50523
spec 49283 12792 49284
subst 50507 50509 50436 50524 50525
refl 50448
law 50527
subst 50506 50446 50436 50526 50528
subst 50452 50453 50440 50504 50529
spec 12309 50436 12316
subst 50439 50448 50440 50530 50531
subst 50439 50440 50433 50445 50532
* 12230 1603
* 11128 12225
= 50535 12307
= 12225 0
* 16196 8
= 12285 0
+ 809 72
= 12288 0
+ 8 72
= 12291 28
refl 50542
law 50544
subst 50543 72 12792 12806 50545
= 12288 50057
refl 50540
law 50548
subst 50547 809 8 41712 50549
subst 50541 50542 50436 50546 50550
= 49353 49356
spec 12314 20 12315
spec 50552 8 50553
subst 50539 50540 50436 50551 50554
= 12225 13524
refl 1603
law 50557
subst 50556 192 16196 24233 50558
subst 50537 50538 50436 50555 50559
refl 50534
law 50561
subst 50536 1603 50436 50560 50562
* 0 12225
= 50426 50564
subst 50565 261 12230 12279 50429
subst 50435 50534 50437 50563 50566
subst 50435 50437 50433 50533 50567
subst 50434 50425 50433 50568 50429
* 16196 34877
* 12230 34879
= 50571 0
+ 12792 14393
+ 34877 50573
+ 4726 12632
+ 34879 50575
= 50576 0
+ 3362 50573
+ 8 50578
+ 4721 50575
+ 20 50580
= 50581 28
= 50580 0
+ 12792 50457
+ 4721 12632
+ 4726 50585
= 50586 32132
refl 50584
law 50588
subst 50587 50457 50431 50460 50589
+ 4721 32132
+ 4726 34881
= 50591 50592
+ 1315 11
+ 1315 0
+ 8 50595
= 50594 50596
all 50597
spec 37 3362 5550
spec 50598 12792 50599
spec 50593 14393 50600
subst 50583 50584 50432 50590 50601
refl 50579
law 50603
subst 50582 50578 50432 50602 50604
spec 34883 50573 34884
subst 50577 50579 50433 50605 50606
* 54 34877
* 20 34877
+ 50608 50609
* 54 34879
* 136 34879
+ 50611 50612
= 50613 0
+ 34877 50609
+ 34879 50612
= 50616 34880
= 50612 0
+ 72 50126
* 136 4721
+ 640 50620
= 50621 0
+ 12792 50126
+ 4726 50620
= 50624 32132
= 50620 0
* 12792 136
spec 12799 136 12800
= 12629 10521
refl 50136
law 50630
subst 50629 72 12792 12806 50631
= 0 12629
spec 12812 136 12813
subst 50633 50136 50126 50634 50631
subst 50626 50136 50627 50632 50635
subst 50626 50627 14393 50628 50636
refl 50623
law 50638
subst 50625 50126 14393 50637 50639
+ 0 50620
= 50621 50641
refl 50619
law 50643
subst 50642 72 12792 12806 50644
subst 50622 50623 50573 50640 50645
* 136 28
+ 640 670
= 50647 50648
spec 12251 8 12252
spec 50649 3362 50650
subst 50618 50619 50573 50646 50651
refl 50615
law 50653
subst 50617 50609 50573 50652 50654
+ 0 50612
= 50613 50656
= 50611 0
+ 809 49845
* 54 4721
+ 4035 50660
= 50661 0
+ 8 49845
+ 20 50660
= 50664 28
spec 59 3362 5550
refl 50663
law 50667
subst 50665 49845 3362 50666 50668
+ 0 50660
= 50661 50670
refl 50659
law 50672
subst 50671 809 8 41712 50673
subst 50662 50663 34877 50669 50674
spec 49283 3362 49284
subst 50658 50659 34877 50675 50676
refl 50610
law 50678
subst 50657 50608 34877 50677 50679
subst 50614 50615 50574 50655 50680
spec 50552 34877 50553
subst 50572 50610 50574 50681 50682
subst 50572 50574 50433 50607 50683
* 16196 3092
* 12230 16619
= 50686 49353
= 16619 0
* 12230 8
* 11128 20
= 50690 0
+ 809 172
+ 4035 170
= 50693 0
+ 8 172
+ 20 170
= 50696 28
refl 50695
law 50698
subst 50697 172 3362 12695 50699
+ 0 170
= 50693 50701
refl 50692
law 50703
subst 50702 809 8 41712 50704
subst 50694 50695 34877 50700 50705
spec 12309 8 12316
subst 50691 50692 34877 50706 50707
= 16619 13524
refl 3092
law 50710
subst 50709 261 12230 12279 50711
subst 50688 50689 34877 50708 50712
refl 50685
law 50714
subst 50687 3092 34877 50713 50715
* 0 16619
= 50422 50717
refl 50416
law 50719
subst 50718 192 16196 24233 50720
subst 50424 50685 50570 50716 50721
subst 50424 50570 50433 50684 50722
subst 50424 50433 50425 50569 50723
subst 50424 50425 5196 50430 50724
subst 50423 50416 5196 50725 50720
* 11593 0
= 50727 50299
= 0 50419
= 50419 0
* 1056 261
* 50731 5196
* 1063 447
* 50733 11593
* 0 11593
= 50734 50735
spec 18873 261 18874
refl 50732
law 50738
subst 50736 50731 5196 50737 50739
= 0 50734
* 50733 0
* 1063 742
= 50742 50743
spec 18900 261 18901
spec 50744 5196 50745
subst 50741 50732 50417 50746 50739
subst 50730 50732 50250 50740 50747
refl 50417
law 50749
subst 50729 50417 50250 50748 50750
refl 50251
law 50752
subst 50728 50250 50417 50751 50753
subst 50421 5196 50416 50726 50754
* 16619 0
* 5484 50756
* 50422 7830
= 50757 50758
* 5981 62
* 739 7925
= 50760 50761
all 50762
* 16633 62
* 1448 73
= 50764 50765
all 50766
all 50767
spec 915 192 5550
spec 50768 1056 50769
spec 50763 3092 50770
spec 50759 50282 50771
subst 50415 50418 50251 50755 50772
refl 50303
law 50774
subst 50414 50303 50251 50773 50775
refl 50297
law 50777
subst 50413 50251 50303 50776 50778
subst 50302 50305 50288 50411 50779
+ 50294 0
= 50295 50781
refl 50293
law 50783
subst 50782 50249 50252 5550 50784
subst 50296 50297 50288 50780 50785
+ 50275 0
* 11594 50787
+ 50294 50389
= 50788 50789
* 11631 11
+ 50265 50395
= 50791 50792
all 50793
spec 77 5197 5550
spec 50794 50283 50795
spec 50790 0 50796
subst 50291 50293 50288 50786 50797
mp 50289 50290 50798
intro 50799
mp 50281 50285 50800
intro 50801
mp 50273 5550 50802
intro 50803
gen 50804
mp 50255 50264 50805
intro 50806
dne 50807
mp 50248 5550 50808
intro 50809
gen 50810
mp 50194 50239 50811
intro 50812
dne 50813
mp 50191 5550 50814
intro 50815
gen 50816
mp 350 5550 50817
intro 50818
dne 50819
intro 50820
intro 50821
intro 50822
intro 50823
gen 50824
gen 50825
gen 50826
gen 50827
mp 957 50181 50828
intro 50829
* 758 72
= 50831 0
* 136 86
* 136 72
* 151 50834
= 50835 0
* 136 14333
* 170 172
= 0 50838
spec 12701 73 12702
refl 911
law 50841
subst 50839 911 50837 50840 50842
= 50835 4568
= 50834 0
* 20 172
= 0 50846
= 50846 0
= 50846 73
refl 14333
law 50850
subst 50849 73 13524 14362 50851
subst 50848 50124 14391 50145 50852
subst 50847 14333 14391 50853 50851
= 50834 670
refl 86
law 50856
subst 50855 62 67 13527 50857
subst 50845 14417 14391 14442 50858
subst 50845 14391 14333 50854 50859
refl 50833
law 50861
subst 50844 86 14333 50860 50862
subst 50836 50837 911 50843 50863
spec 49209 62 49210
subst 50832 50833 911 50864 50865
gen 50866
gen 50867
gen 50868
gen 50869
mp 916 50830 50870
intro 50871
mp 511 23789 5550
* 20 535
s 50874
= 2137 50875
imp 50876 92
all 50877
imp 50878 92
s 62
* 9 50880
= 50881 903
spec 50877 50880 5550
s 67
* 217 50884
* 0 11464
s 50886
= 50885 50887
subst 580 8 217 5550 11713
* 9 8
s 50890
* 21433 50891
= 50892 0
+ 11464 50886
+ 11464 50894
+ 11464 50895
+ 0 50896
+ 0 50897
+ 0 50898
+ 54 50899
+ 54 50900
* 217 217
* 217 50902
s 50903
* 9 362
s 50905
= 0 50906
= 50906 0
+ 50900 54
+ 359 902
+ 359 50910
+ 359 50911
+ 8 50912
+ 8 50913
+ 8 50914
+ 54 50915
+ 50916 54
= 50917 0
+ 50899 54
+ 54 50919
+ 50915 54
+ 54 50921
= 50922 255
= 50921 0
+ 54 50898
+ 0 50925
spec 21973 50898 21975
+ 50898 54
+ 0 50928
+ 50914 54
+ 8 50930
= 50931 11
= 50930 0
+ 54 50897
+ 0 50934
spec 21973 50897 21975
+ 50897 54
+ 0 50937
+ 50913 54
+ 8 50939
= 50940 11
= 50939 0
+ 54 50896
+ 0 50943
spec 21973 50896 21975
+ 50896 54
+ 0 50946
+ 50912 54
+ 8 50948
= 50949 11
= 50948 0
+ 54 50895
+ 11464 50952
+ 359 255
+ 54 368
= 50954 50955
+ 535 11
+ 8 536
= 50957 50958
all 50959
spec 37 11464 5550
spec 50960 54 50961
spec 50956 50895 50962
+ 50895 54
+ 11464 50964
+ 50911 54
+ 359 50966
= 50967 368
= 50966 0
+ 54 50894
+ 11464 50970
spec 50956 50894 50962
+ 50894 54
+ 11464 50973
+ 50910 54
+ 359 50975
= 50976 368
= 50975 0
+ 54 50886
+ 11464 50979
spec 50956 50886 50962
+ 50886 54
+ 11464 50982
+ 902 54
+ 359 50984
= 50985 368
+ 902 0
+ 0 902
= 50987 50988
spec 18 50886 5550
spec 50989 54 50990
refl 50983
law 50992
subst 50986 50982 50979 50991 50993
+ 50910 0
+ 359 50987
= 50995 50996
+ 535 8
+ 50998 0
= 50999 50957
all 51000
spec 26 11464 5550
spec 51001 50886 51002
spec 50997 54 51003
subst 50978 50983 50980 50994 51004
subst 50978 50980 50970 50981 51005
refl 50974
law 51007
subst 50977 50973 50970 51006 51008
+ 50911 0
+ 359 50995
= 51010 51011
spec 51001 50894 51002
spec 51012 54 51013
subst 50969 50974 50971 51009 51014
subst 50969 50971 50952 50972 51015
refl 50965
law 51017
subst 50968 50964 50952 51016 51018
+ 50912 0
+ 359 51010
= 51020 51021
spec 51001 50895 51002
spec 51022 54 51023
subst 50951 50965 50953 51019 51024
subst 50951 50953 50943 50963 51025
refl 50947
law 51027
subst 50950 50946 50943 51026 51028
+ 50913 0
+ 8 51020
= 51030 51031
spec 25 50896 22040
spec 51032 54 51033
subst 50942 50947 50944 51029 51034
subst 50942 50944 50934 50945 51035
refl 50938
law 51037
subst 50941 50937 50934 51036 51038
+ 50914 0
+ 8 51030
= 51040 51041
spec 25 50897 22040
spec 51042 54 51043
subst 50933 50938 50935 51039 51044
subst 50933 50935 50925 50936 51045
refl 50929
law 51047
subst 50932 50928 50925 51046 51048
+ 50915 0
+ 8 51040
= 51050 51051
spec 25 50898 22040
spec 51052 54 51053
subst 50924 50929 50926 51049 51054
subst 50924 50926 50900 50927 51055
refl 50920
law 51057
subst 50923 50919 50900 51056 51058
+ 50916 0
+ 54 51050
= 51060 51061
spec 21982 50899 21983
spec 51062 54 51063
subst 50918 50920 50901 51059 51064
s 50900
= 0 50917
+ 50900 1
s 51068
+ 50916 1
s 51070
= 51071 217
add0 50900
law 51073
refl 51069
law 51075
subst 51072 51068 50900 51074 51076
addS 50900 1
law 51078
subst 50918 51069 51066 51077 51079
refl 50909
law 51081
subst 51067 50909 51066 51080 51082
= 50906 217
= 50905 0
+ 0 11464
+ 0 51086
+ 54 51087
* 255 51088
+ 8 359
+ 8 51090
+ 54 51091
* 12310 51092
= 51093 0
+ 0 50895
+ 51088 51095
+ 8 50911
+ 51092 51097
= 51098 0
+ 51087 51095
+ 54 51100
+ 51091 51097
+ 54 51102
= 51103 255
= 51102 0
+ 51086 51095
+ 0 51106
+ 51090 51097
+ 8 51108
= 51109 11
= 51108 0
+ 11464 51095
+ 0 51112
+ 359 51097
+ 8 51114
= 51115 11
+ 359 11
+ 8 368
= 51117 51118
spec 50960 0 50961
spec 51119 50895 51120
refl 51113
law 51122
subst 51116 51112 50897 51121 51123
+ 51090 0
= 51125 51118
spec 25 11464 22040
spec 51126 51095 51127
subst 51111 51113 50898 51124 51128
refl 51107
law 51130
subst 51110 51106 50898 51129 51131
+ 51091 0
+ 8 51125
= 51133 51134
spec 25 51086 22040
spec 51135 51095 51136
subst 51105 51107 50899 51132 51137
refl 51101
law 51139
subst 51104 51100 50899 51138 51140
+ 51092 0
+ 54 51133
= 51142 51143
spec 21982 51087 21983
spec 51144 51095 51145
subst 51099 51101 50900 51141 51146
* 54 51088
* 0 51088
+ 51148 51149
* 54 51092
* 8 51092
+ 51151 51152
= 51153 0
+ 51088 51149
+ 51092 51152
= 51156 51142
= 51152 0
* 0 51087
+ 55 51159
* 8 51091
+ 3394 51161
= 51162 0
+ 0 51159
+ 8 51161
= 51165 11
= 51161 0
* 0 51086
+ 11464 51168
* 8 51090
+ 359 51170
= 51171 368
* 8 11
+ 359 62
= 51173 51174
spec 76 0 10684
spec 51175 11464 51176
refl 51169
law 51178
subst 51172 51168 50894 51177 51179
spec 51175 51086 51176
subst 51167 51169 50895 51180 51181
refl 51164
law 51183
subst 51166 51159 50895 51182 51184
+ 0 51161
= 51162 51186
refl 51160
law 51188
subst 51187 55 0 10692 51189
subst 51163 51164 51095 51185 51190
spec 10699 51087 10700
subst 51158 51160 51095 51191 51192
refl 51155
law 51194
subst 51157 51149 51095 51193 51195
+ 0 51152
= 51153 51197
= 51151 0
* 54 51087
+ 340 51200
* 54 51091
+ 340 51202
= 51203 0
+ 54 51200
+ 54 51202
= 51206 255
= 51202 0
* 54 51086
+ 58 51209
* 54 51090
+ 809 51211
= 51212 0
+ 0 51209
+ 8 51211
= 51215 11
= 51211 0
* 54 11464
+ 58 51218
* 54 359
+ 809 51220
= 51221 0
+ 0 51218
+ 8 51220
= 51224 11
spec 59 11464 5550
refl 51223
law 51227
subst 51225 51218 11464 51226 51228
+ 0 51220
= 51221 51230
refl 51219
law 51232
subst 51231 58 0 16306 51233
subst 51222 51223 51086 51229 51234
spec 24201 0 24202
spec 24200 11464 51236
subst 51217 51219 51086 51235 51237
refl 51214
law 51239
subst 51216 51209 51086 51238 51240
+ 0 51211
= 51212 51242
refl 51210
law 51244
subst 51243 58 0 16306 51245
subst 51213 51214 51087 51241 51246
spec 24200 51086 51236
subst 51208 51210 51087 51247 51248
refl 51205
law 51250
subst 51207 51200 51087 51249 51251
+ 0 51202
= 51203 51253
refl 51201
law 51255
subst 51254 340 54 21841 51256
subst 51204 51205 51088 51252 51257
spec 24197 51087 24203
subst 51199 51201 51088 51258 51259
refl 51150
law 51261
subst 51198 51148 51088 51260 51262
subst 51154 51155 51096 51196 51263
spec 12314 0 12315
spec 12313 51088 51265
subst 51094 51150 51096 51264 51266
subst 51094 51096 50900 51147 51267
* 255 50902
* 12310 362
= 51270 12311
= 362 0
* 255 255
* 12310 12310
= 51274 0
+ 255 51086
spec 21981 51086 21984
* 0 255
+ 24195 51278
* 54 12310
* 8 12310
+ 51280 51281
= 51282 0
+ 255 51278
+ 12310 51281
= 51285 21980
= 51281 0
+ 55 11464
+ 3394 359
+ 0 359
= 51289 51290
refl 51288
law 51292
subst 51291 55 0 10692 51293
spec 10699 0 10700
subst 51287 51288 51086 51294 51295
refl 51284
law 51297
subst 51286 51278 51086 51296 51298
+ 0 51281
= 51282 51300
= 51280 0
+ 340 809
= 51303 0
+ 54 58
+ 54 809
= 51306 255
refl 51305
law 51308
subst 51307 58 0 16306 51309
= 51303 22088
refl 24196
law 51312
subst 51311 340 54 21841 51313
subst 51304 51305 255 51310 51314
spec 24197 0 24203
subst 51302 24196 255 51315 51316
refl 51279
law 51318
subst 51301 24195 255 51317 51319
subst 51283 51284 51276 51299 51320
spec 12313 255 51265
subst 51275 51279 51276 51321 51322
subst 51275 51276 51088 51277 51323
* 255 217
* 12310 9
= 51326 12311
refl 51325
law 51328
subst 51327 217 255 22008 51329
* 0 9
= 362 51331
refl 50902
law 51333
subst 51332 217 255 22008 51334
subst 51272 51325 51273 51330 51335
subst 51272 51273 51088 51324 51336
refl 51269
law 51338
subst 51271 50902 51088 51337 51339
* 0 362
= 50905 51341
refl 50903
law 51343
subst 51342 217 255 22008 51344
subst 51085 51269 51089 51340 51345
subst 51085 51089 50900 51268 51346
refl 50904
law 51348
subst 51084 50903 50900 51347 51349
subst 50908 51066 50909 51083 51350
subst 50908 50909 50901 51065 51351
subst 50907 50904 50901 51352 51349
+ 54 51086
* 24658 51354
+ 54 12310
+ 54 51090
* 51356 51357
= 51358 0
+ 0 51095
+ 54 51360
+ 51354 51361
+ 8 51097
+ 54 51363
+ 51357 51364
= 51365 0
+ 51086 51361
+ 54 51367
+ 51090 51364
+ 54 51369
= 51370 255
= 51369 0
+ 11464 51361
+ 0 51373
+ 359 51364
+ 8 51375
= 51376 11
= 51375 0
+ 11464 51360
+ 54 51379
+ 359 51363
+ 54 51381
= 51382 255
= 51381 0
spec 51119 51095 51120
subst 51384 51113 50898 51124 51385
refl 51380
law 51387
subst 51383 51379 50898 51386 51388
spec 50956 51360 50962
subst 51378 51380 50925 51389 51390
refl 51374
law 51392
subst 51377 51373 50925 51391 51393
spec 51126 51361 51127
subst 51372 51374 50926 51394 51395
subst 51372 50926 50900 50927 51396
refl 51368
law 51398
subst 51371 51367 50900 51397 51399
+ 51357 0
+ 54 51125
= 51401 51402
spec 21982 51086 21983
spec 51403 51361 51404
subst 51366 51368 50901 51400 51405
* 54 51354
* 255 51354
+ 51407 51408
* 54 51357
* 12310 51357
+ 51410 51411
= 51412 0
+ 51354 51408
+ 51357 51411
= 51415 51401
= 51411 0
+ 0 50894
+ 51354 51418
+ 8 50910
+ 51357 51420
= 51421 0
+ 51086 51418
+ 54 51423
+ 51090 51420
+ 54 51425
= 51426 255
= 51425 0
+ 11464 51418
+ 0 51429
+ 359 51420
+ 8 51431
= 51432 11
spec 51119 50894 51120
refl 51430
law 51435
subst 51433 51429 51095 51434 51436
spec 51126 51418 51127
subst 51428 51430 51360 51437 51438
refl 51424
law 51440
subst 51427 51423 51360 51439 51441
spec 51403 51418 51404
subst 51422 51424 51361 51442 51443
* 0 51354
+ 51407 51445
* 8 51357
+ 51410 51447
= 51448 0
+ 51354 51445
+ 51357 51447
= 51451 51401
= 51447 0
+ 55 51168
+ 3394 51170
= 51455 0
+ 0 51168
+ 8 51170
= 51458 11
refl 51457
law 51460
subst 51459 51168 50894 51177 51461
+ 0 51170
= 51455 51463
refl 51454
law 51465
subst 51464 55 0 10692 51466
subst 51456 51457 51418 51462 51467
spec 10699 51086 10700
subst 51453 51454 51418 51468 51469
refl 51450
law 51471
subst 51452 51445 51418 51470 51472
+ 0 51447
= 51448 51474
= 51410 0
+ 340 51209
+ 340 51211
= 51478 0
+ 54 51209
+ 54 51211
= 51481 255
refl 51480
law 51483
subst 51482 51209 51086 51238 51484
= 51478 51242
refl 51477
law 51487
subst 51486 340 54 21841 51488
subst 51479 51480 51354 51485 51489
spec 24197 51086 24203
subst 51476 51477 51354 51490 51491
refl 51446
law 51493
subst 51475 51407 51354 51492 51494
subst 51449 51450 51419 51473 51495
spec 12313 51354 51265
subst 51417 51446 51419 51496 51497
subst 51417 51419 51361 51444 51498
refl 51414
law 51500
subst 51416 51408 51361 51499 51501
+ 0 51411
= 51412 51503
refl 51409
law 51505
subst 51504 51407 51354 51492 51506
subst 51413 51414 51362 51502 51507
* 51356 0
+ 58 12311
= 51509 51510
spec 12314 255 12315
spec 51511 51354 51512
subst 51359 51409 51362 51508 51513
subst 51359 51362 50901 51406 51514
* 217 0
s 51516
* 24658 51517
* 51356 50891
= 51519 51509
= 50891 0
+ 51086 54
+ 51090 54
= 51523 0
+ 54 11464
+ 0 51525
spec 21973 11464 21975
+ 11464 54
+ 0 51528
+ 359 54
+ 8 51530
= 51531 11
= 368 51290
spec 18 11464 5550
spec 51533 54 51534
refl 51529
law 51536
subst 51532 51528 51525 51535 51537
spec 51126 54 51127
subst 51524 51529 51526 51538 51539
subst 51524 51526 51354 51527 51540
s 51086
= 0 51523
+ 51086 1
s 51544
+ 51090 1
s 51546
= 51547 217
add0 51086
law 51549
refl 51545
law 51551
subst 51548 51544 51086 51550 51552
addS 51086 1
law 51554
subst 51524 51545 51542 51553 51555
refl 51522
law 51557
subst 51543 51522 51542 51556 51558
= 50891 217
= 50890 0
* 255 0
* 12310 8
= 51563 0
+ 58 11464
+ 809 359
= 51566 51290
refl 51565
law 51568
subst 51567 58 0 16306 51569
spec 12313 0 51265
subst 51564 51565 51086 51570 51571
= 50890 67
refl 51516
law 51574
subst 51573 217 255 22008 51575
subst 51561 51562 51086 51572 51576
refl 51517
law 51578
subst 51560 51516 51086 51577 51579
subst 51521 51542 51522 51559 51580
subst 51521 51522 51354 51541 51581
refl 51518
law 51583
subst 51520 51517 51354 51582 51584
* 0 50891
= 50892 51586
s 217
= 21433 0
+ 255 54
+ 12310 54
= 51591 0
+ 54 21867
+ 54 16218
= 51594 255
refl 51593
law 51596
subst 51595 21867 255 21992 51597
spec 21981 54 21984
subst 51592 51593 24658 51598 51599
s 255
= 0 51591
+ 255 1
s 51603
+ 12310 1
s 51605
= 51606 217
add0 255
law 51608
refl 51604
law 51610
subst 51607 51603 255 51609 51611
addS 255 1
law 51613
subst 51592 51604 51601 51612 51614
refl 51590
law 51616
subst 51602 51590 51601 51615 51617
= 21433 217
refl 51588
law 51620
subst 51619 217 255 22008 51621
subst 51589 51601 51590 51618 51622
subst 51589 51590 24658 51600 51623
* 51588 51517
refl 51625
law 51626
subst 51587 51588 24658 51624 51627
subst 50893 51518 51355 51585 51628
subst 50893 51355 50901 51515 51629
subst 50893 50901 50904 51353 51630
subst 50888 217 8 50889 51631
mp 50882 50883 51632
intro 51633
mp 50879 5550 51634
intro 51635
gen 51636
mp 220 50873 51637
intro 51638
dne 51639
intro 51640
gen 51641
mp 909 50872 51642
intro 51643
imp 511 11411
all 51645
imp 51646 891
imp 51647 92
imp 51648 92
imp 511 51649
imp 51650 92
imp 51651 92
all 51652
imp 51653 92
imp 899 51654
all 51655
imp 511 11430
all 51657
imp 51658 224
imp 51659 92
imp 51660 92
imp 511 51661
imp 51662 92
imp 51663 92
all 51664
imp 51665 92
ind 899
= 62 192
imp 51668 92
all 51669
imp 51670 92
imp 4473 51671
imp 511 51672
all 51673
imp 126 92
imp 51674 51675
imp 51676 92
imp 51677 92
imp 259 51678
imp 51679 92
spec 51664 217 5550
mp 259 5550 50196
= 255 1
imp 51683 92
all 51684
imp 51685 92
spec 205 1 5550
spec 9037 0 9038
spec 9036 1 51688
mp 511 51689 5550
mp 4473 51690 5550
mp 51686 51687 51691
intro 51692
dne 51693
intro 51694
intro 51695
gen 51696
mp 51674 5550 51697
mp 126 51698 47156
intro 51699
mp 51677 51682 51700
intro 51701
mp 51680 51681 51702
intro 51703
mp 51666 51667 51704
imp 511 5299
all 51706
imp 51707 33411
imp 51708 92
imp 51709 92
imp 511 51710
imp 51711 92
imp 51712 92
all 51713
imp 51714 92
= 255 4218
imp 51716 92
all 51717
imp 51718 92
= 62 5286
imp 51720 92
all 51721
imp 51722 92
imp 11409 51723
imp 511 51724
all 51725
= 137 4218
imp 51727 92
all 51728
imp 51729 92
imp 51730 92
imp 51726 51731
imp 51732 92
imp 51733 92
imp 51719 51734
imp 51735 92
spec 51713 51331 5550
= 255 192
imp 51738 92
all 51739
imp 51740 92
spec 869 9 31037
mp 511 51742 5550
spec 259 8 5550
mp 51741 51743 51744
mp 51719 5550 51745
= 0 192
imp 51747 92
spec 17272 192 17273
imp 511 5267
spec 51750 0 5550
mp 511 51751 5550
spec 607 20 12104
spec 233 192 12106
mp 11409 51754 5550
mp 51748 51755 5550
mp 265 51753 51756
mp 887 51752 51757
mp 424 51749 51758
mp 51723 5550 51759
intro 51760
= 67 4218
spec 51721 8 5550
= 13524 5286
subst 425 0 192 5550 10059
= 266 24237
spec 69 192 5550
spec 51766 8 51767
subst 51764 192 0 51765 51768
mp 51762 51763 51769
intro 51770
mp 51723 5550 51771
intro 51772
mp 51748 51761 51773
intro 51774
dne 51775
intro 51776
intro 51777
gen 51778
mp 51726 5550 51779
= 11 4218
imp 51781 92
all 51782
imp 51783 92
spec 5548 51331 31625
mp 145 51785 5550
spec 517 0 5550
spec 516 9 51787
mp 51741 51788 51744
mp 51784 51786 51789
mp 51730 51780 51790
intro 51791
mp 51733 51746 51792
intro 51793
mp 51736 51737 51794
intro 51795
intro 51796
mp 145 5550 5550
intro 51798
intro 51799
mp 892 5550 51800
intro 51801
dne 51802
mp 145 51797 51803
intro 51804
mp 890 5550 5550
intro 51806
intro 51807
mp 892 5550 51808
intro 51809
dne 51810
mp 890 51805 51811
intro 51812
mp 893 5550 5550
intro 51814
intro 51815
mp 895 5550 51816
intro 51817
dne 51818
mp 893 51813 51819
intro 51820
mp 895 5550 46620
intro 51822
dne 51823
mp 511 51821 51824
intro 51825
mp 896 51826 5550
mp 51715 5550 51827
intro 51828
gen 51829
mp 898 5550 51830
intro 51831
dne 51832
intro 51833
gen 51834
mp 51656 51705 51835
gen 51836
mp 901 51644 51837
intro 51838
= 4568 640
imp 51840 92
all 51841
imp 51842 92
* 136 67
= 51844 72
spec 51841 67 5550
= 33807 0
subst 15171 670 20 5550 15173
spec 12545 8 12551
subst 15159 15155 51844 51849 15173
subst 51847 15155 72 51848 51850
mp 51845 51846 51851
intro 51852
mp 51843 5550 51853
intro 51854
gen 51855
mp 874 5550 51856
intro 51857
dne 51858
intro 51859
gen 51860
gen 51861
gen 51862
mp 883 51839 51863
intro 51864
+ 340 0
= 51866 72
imp 51867 92
all 51868
imp 51869 92
= 51866 8
imp 51871 92
all 51872
imp 51873 92
imp 51874 511
imp 344 51875
spec 9037 340 9038
spec 51876 62 51877
= 54 340
spec 29137 340 29138
refl 340
law 51881
subst 9225 340 54 21841 51882
mp 51879 51880 51883
mp 344 51878 51884
= 51866 172
imp 51886 92
all 51887
imp 51888 92
imp 511 51889
imp 635 51890
= 37382 768
imp 51892 92
all 51893
imp 51894 92
imp 132 51895
imp 920 51896
all 51897
spec 37390 8 37391
spec 51898 54 51899
spec 51891 0 51900
mp 456 51901 5550
mp 511 51902 5550
mp 51870 51885 51903
intro 51904
intro 51905
gen 51906
gen 51907
mp 871 51865 51908
intro 51909
s 12526
+ 51911 0
= 51912 833
imp 51913 92
all 51914
imp 51915 92
+ 838 12526
= 54 51917
imp 51918 92
all 51919
imp 51920 92
imp 51921 92
imp 51916 51922
imp 51923 92
imp 44719 51924
imp 827 51925
all 51926
all 51927
imp 51928 44731
imp 51929 92
imp 51930 92
imp 21706 51931
imp 51932 92
imp 51933 92
all 51934
imp 51935 92
spec 860 54 5550
s 3362
+ 51938 0
= 51939 44757
imp 51940 92
all 51941
imp 51942 92
+ 44762 3362
= 54 51944
imp 51945 92
all 51946
imp 51947 92
imp 51948 92
imp 51943 51949
imp 51950 92
imp 44755 51951
imp 827 51952
all 51953
all 51954
imp 51955 44775
imp 51956 92
imp 51957 92
imp 21773 51958
imp 51959 92
spec 51934 54 5550
mp 51955 5550 44795
mp 21773 51962 21885
intro 51963
mp 51957 21886 51964
intro 51965
mp 51960 51961 51966
intro 51967
mp 51936 51937 51968
intro 51969
gen 51970
mp 863 51910 51971
intro 51972
imp 706 215
+ 3672 0
= 51975 20
imp 51976 92
imp 715 51977
imp 51978 92
imp 51979 92
all 51980
imp 51981 92
imp 711 51982
imp 51983 92
imp 51974 51984
imp 51985 92
imp 51986 92
all 51987
spec 666 0 5550
spec 665 315 51989
= 20 716
imp 51991 92
= 20 802
imp 51992 51993
imp 51994 92
all 51995
imp 51996 92
imp 706 580
= 717 136
imp 51999 92
all 52000
imp 52001 92
imp 52002 92
imp 715 52003
imp 52004 92
imp 711 52005
imp 52006 92
imp 51998 52007
imp 52008 92
imp 52009 92
all 52010
imp 502 668
= 689 151
imp 52013 92
all 52014
imp 52015 92
imp 52016 92
imp 351 52017
imp 52018 92
imp 456 52019
imp 52020 92
imp 52012 52021
imp 52022 92
imp 52023 92
all 52024
imp 52025 92
spec 704 8 5550
spec 52026 315 52027
imp 22272 92
= 20 3672
imp 52030 92
= 20 21955
imp 52031 52032
spec 22271 8 5550
+ 4050 0
= 52035 23800
refl 21955
law 52037
subst 52036 54 0 16730 52038
+ 4050 8
= 0 52040
imp 706 502
= 52035 136
imp 52043 92
imp 715 52044
imp 52045 92
imp 52046 92
all 52047
imp 52048 92
imp 711 52049
imp 52050 92
imp 52042 52051
imp 52052 92
imp 706 630
+ 3739 0
= 52055 151
imp 52056 92
imp 715 52057
imp 52058 92
imp 52059 92
all 52060
imp 52061 92
imp 711 52062
imp 52063 92
imp 52054 52064
imp 52065 92
imp 706 668
= 717 151
imp 52068 92
all 52069
imp 52070 92
imp 52071 92
imp 715 52072
imp 52073 92
imp 711 52074
imp 52075 92
imp 52067 52076
imp 52077 92
imp 52078 52043
imp 52066 52079
= 52035 733
imp 52081 92
imp 715 52082
imp 52083 92
imp 52084 92
all 52085
imp 52086 92
imp 711 52087
imp 52088 92
imp 52042 52089
imp 52090 92
imp 706 9606
= 717 733
imp 52093 92
all 52094
imp 52095 92
imp 52096 92
imp 715 52097
imp 52098 92
imp 711 52099
imp 52100 92
imp 52092 52101
imp 52102 92
= 51975 151
imp 52103 52104
imp 52091 52105
all 52106
= 641 1056
imp 52108 92
imp 639 52109
imp 52110 92
imp 52111 92
all 52112
imp 52113 92
imp 635 52114
imp 52115 92
imp 631 52116
imp 52117 92
imp 630 4895
= 671 1056
imp 52120 92
all 52121
imp 52122 92
imp 52123 92
imp 615 52124
imp 52125 92
imp 635 52126
imp 52127 92
imp 52119 52128
imp 52129 92
imp 52130 18231
imp 52118 52131
all 52132
all 52133
spec 798 20 5550
spec 52134 315 52135
spec 52107 8 52136
spec 52080 0 52137
mp 52053 52138 5550
mp 52009 52139 5550
refl 51975
law 52141
subst 52041 51975 20 52140 52142
subst 12426 51975 21955 52039 52143
intro 52144
imp 52078 729
spec 731 20 5550
spec 52146 0 52147
mp 52009 52148 5550
= 52035 4050
+ 4050 1
= 52151 0
= 0 4050
= 4050 0
= 24123 0
= 24125 0
= 24127 28
refl 22083
law 52158
subst 52157 809 8 41712 52159
+ 0 4035
= 24125 52161
refl 22080
law 52163
subst 52162 809 8 41712 52164
subst 52156 22083 22021 52160 52165
spec 22094 8 22095
subst 52155 22080 22021 52166 52167
= 4050 13524
refl 3672
law 52170
subst 52169 315 21821 21839 52171
subst 52154 22077 22021 52168 52172
subst 52153 3672 22021 52173 52171
+ 22021 1
add0 22021
law 52176
= 52151 2
+ 3672 1
refl 52179
law 52180
subst 52178 3672 22021 52173 52181
subst 52152 52175 22021 52177 52182
subst 52152 22021 3672 52174 52183
subst 52150 1 0 16786 52184
subst 12426 51975 3672 52185 52143
mp 52030 5550 52186
intro 52187
mp 216 52149 52188
mp 325 52145 52189
intro 52190
mp 52033 52034 52191
intro 52192
mp 52029 5550 52193
intro 52194
gen 52195
mp 52011 52028 52196
intro 52197
dne 52198
mp 51997 5550 52199
intro 52200
gen 52201
mp 51988 51990 52202
intro 52203
dne 52204
gen 52205
mp 808 51973 52206
intro 52207
imp 4638 630
+ 758 0
= 52210 733
imp 52211 92
imp 767 52212
imp 52213 92
imp 52214 92
all 52215
imp 52216 92
imp 920 52217
imp 52218 92
imp 52209 52219
imp 52220 92
imp 18310 645
imp 52221 52222
imp 920 52223
imp 18341 773
imp 18329 52225
imp 6374 52226
all 52227
imp 18368 92
imp 615 52229
imp 52230 92
imp 18367 52231
imp 18355 52232
imp 635 52233
all 52234
all 52235
spec 792 136 5550
spec 52236 20 52237
spec 52228 8 52238
spec 52224 0 52239
mp 635 52240 17909
mp 652 52241 5550
mp 682 52242 5550
mp 617 5550 5550
intro 52244
intro 52245
mp 619 52243 52246
intro 52247
dne 52248
mp 617 5550 52249
intro 52250
= 993 0
mp 669 5550 5550
intro 52253
intro 52254
mp 681 5550 52255
intro 52256
dne 52257
mp 630 52258 5550
spec 6 0 5550
= 993 16
spec 52 8 5550
= 640 13524
subst 52263 20 1 5550 14118
subst 14112 35011 1 52262 52264
refl 616
law 52266
subst 52261 72 1 52265 52267
subst 52252 5 0 52260 52268
subst 52252 0 136 52259 52269
mp 617 5550 52270
intro 52271
mp 4689 52251 52272
intro 52273
dne 52274
intro 52275
intro 52276
gen 52277
gen 52278
gen 52279
gen 52280
mp 799 52208 52281
intro 52282
mp 649 5550 5550
intro 52284
intro 52285
mp 651 5550 52286
intro 52287
dne 52288
mp 635 52289 5550
= 993 151
imp 52291 92
imp 4644 52292
imp 52293 92
= 4645 733
imp 52295 92
all 52296
imp 52297 92
imp 52298 92
imp 4644 52299
imp 52300 92
imp 757 52296
imp 52302 92
+ 12626 0
= 52304 1056
imp 52305 92
imp 18317 52306
imp 52307 92
imp 4639 92
imp 12426 52309
+ 758 8
= 52311 733
imp 52312 92
imp 1055 52313
imp 52314 92
+ 12626 20
= 52316 1056
imp 52317 92
imp 5483 52318
imp 52319 92
= 19841 1056
imp 52321 92
imp 18317 52322
imp 52323 92
= 151 8
imp 52325 776
imp 52326 92
imp 52324 52327
imp 52320 52328
+ 12627 136
= 52330 1063
imp 52331 92
imp 5980 52332
imp 52333 92
= 10 1063
imp 52335 92
all 52336
imp 52337 92
+ 17573 0
= 52339 1063
imp 52340 92
imp 52338 52341
imp 52342 92
imp 42919 21258
imp 52344 92
imp 52343 52345
imp 52334 52346
all 52347
+ 41794 20
= 52349 1208
imp 52350 92
imp 4301 52351
imp 52352 92
+ 6533 0
= 52354 1208
imp 52355 92
imp 23466 52356
imp 52357 92
= 1056 8
imp 52359 776
imp 52360 92
imp 52358 52361
imp 52353 52362
all 52363
all 52364
+ 19185 20
= 52366 1241
imp 52367 92
imp 5411 52368
imp 52369 92
= 10 1241
imp 52371 92
all 52372
imp 52373 92
+ 6698 0
= 52375 1241
imp 52376 92
imp 52374 52377
imp 52378 92
imp 52379 778
imp 52370 52380
all 52381
all 52382
all 52383
= 759 1598
imp 52385 92
imp 757 52386
imp 52387 92
= 769 1598
imp 52389 92
imp 767 52390
imp 52391 92
imp 52392 778
imp 52388 52393
all 52394
all 52395
all 52396
all 52397
spec 785 733 5550
spec 52398 151 52399
spec 52384 136 52400
spec 52365 8 52401
spec 52348 0 52402
spec 52329 20 52403
mp 52315 52404 5550
mp 52303 52405 5550
mp 4639 5550 5550
intro 52407
intro 52408
mp 52310 52406 52409
intro 52410
dne 52411
subst 52308 8 20 52412 5550
intro 52413
mp 757 5550 5550
mp 52295 52415 5550
intro 52416
mp 52303 52414 52417
mp 763 5550 52418
intro 52419
gen 52420
mp 52297 5550 52421
intro 52422
dne 52423
intro 52424
mp 52298 5550 5550
intro 52426
intro 52427
mp 52300 5550 52428
intro 52429
dne 52430
mp 52298 52425 52431
intro 52432
mp 4644 5550 5550
intro 52434
intro 52435
mp 52300 5550 52436
intro 52437
dne 52438
mp 4644 52433 52439
intro 52440
imp 4638 17957
imp 920 52301
imp 52443 92
imp 52442 52444
mp 52443 5550 5550
intro 52446
intro 52447
mp 52445 5550 52448
intro 52449
dne 52450
mp 920 52451 5550
mp 52301 52441 52452
intro 52453
mp 642 5550 5550
intro 52455
intro 52456
mp 644 5550 52457
intro 52458
dne 52459
mp 642 52454 52460
intro 52461
mp 639 5550 5550
intro 52463
intro 52464
mp 644 5550 52465
intro 52466
dne 52467
mp 639 52462 52468
intro 52469
mp 645 52470 5550
mp 52294 5550 52471
intro 52472
gen 52473
mp 647 52290 52474
intro 52475
dne 52476
intro 52477
intro 52478
intro 52479
gen 52480
gen 52481
gen 52482
gen 52483
mp 793 52283 52484
intro 52485
= 733 217
imp 52487 92
all 52488
spec 610 151 5550
imp 7568 511
imp 23454 52491
spec 9037 192 9038
spec 52492 151 52493
imp 115 259
spec 199 1 5550
spec 52495 20 52496
mp 11428 52497 17904
mp 12982 52494 52498
intro 52415
intro 52500
mp 762 5550 52501
intro 52502
dne 52503
mp 757 52499 52504
mp 6374 52490 52505
= 151 20
imp 774 92
imp 52507 52508
imp 52509 92
* 217 151
+ 52511 136
= 52512 1056
imp 52513 92
imp 21266 52514
imp 52515 92
* 217 20
+ 52517 8
= 52518 1056
imp 52519 92
imp 197 52520
imp 52521 92
imp 9664 22424
imp 10458 52523
spec 238 151 5550
spec 52524 20 52525
= 545 192
imp 52527 92
all 52528
imp 52529 92
+ 49424 20
= 52531 1063
+ 61 151
= 52533 1063
imp 52534 924
imp 52532 52535
imp 52530 52536
+ 1603 136
= 52538 1208
+ 2137 733
= 52540 1208
imp 52541 228
imp 52539 52542
imp 2622 52543
all 52544
+ 3092 151
= 52546 1241
= 1106 1241
imp 52548 228
imp 52547 52549
imp 2292 52550
all 52551
all 52552
= 740 1820
= 743 1820
imp 52555 228
imp 52554 52556
imp 738 52557
all 52558
all 52559
all 52560
all 52561
spec 752 1056 5550
spec 52562 0 52563
spec 47401 8 52564
spec 52553 136 52565
spec 52545 20 52566
spec 52537 151 52567
mp 197 52568 5550
mp 52519 52569 5550
mp 52513 52570 5550
mp 30288 52526 52571
= 1622 192
imp 52573 92
all 52574
imp 52575 92
+ 21584 151
= 52577 1063
+ 61 20
= 52579 1063
imp 52580 9664
imp 52578 52581
imp 52576 52582
= 2910 261
imp 52584 92
all 52585
imp 52586 92
+ 1603 733
= 52588 1208
+ 2137 136
= 52590 1208
imp 52591 228
imp 52589 52592
imp 52587 52593
all 52594
= 1882 447
imp 52596 92
all 52597
imp 52598 92
+ 3092 1056
= 52600 1241
imp 52601 52549
imp 52599 52602
all 52603
all 52604
spec 47401 136 52564
spec 52605 8 52606
spec 52595 151 52607
spec 52583 20 52608
mp 21266 52609 5550
mp 52513 52610 5550
mp 52519 52611 5550
mp 11718 52572 52612
mp 52507 5550 52613
+ 52511 8
= 52512 52615
= 12259 45
imp 52617 52507
spec 42921 8 42922
spec 52618 52511 52619
= 52577 0
= 52531 52579
subst 4895 151 20 52613 8560
refl 52518
law 52624
subst 52622 20 151 52623 52625
= 0 52531
subst 52627 52518 1056 5550 52625
subst 10009 52518 52615 52626 52628
subst 52621 1056 52615 52629 5550
mp 52616 52620 52630
mp 774 52614 52631
intro 52632
intro 52633
mp 52519 5550 5550
intro 52635
intro 52636
mp 52521 5550 52637
intro 52638
dne 52639
mp 52519 52634 52640
intro 52641
mp 197 5550 5550
intro 52643
intro 52644
mp 52521 5550 52645
intro 52646
dne 52647
mp 197 52642 52648
intro 52649
+ 1475 20
= 52651 1063
imp 52652 92
imp 5544 52653
imp 52654 92
subst 52655 733 217 5550 5550
mp 52522 52650 52656
intro 52657
mp 52513 5550 5550
intro 52659
intro 52660
mp 52515 5550 52661
intro 52662
dne 52663
mp 52513 52658 52664
intro 52665
mp 21266 5550 5550
intro 52667
intro 52668
mp 52515 5550 52669
intro 52670
dne 52671
mp 21266 52666 52672
intro 52673
+ 10622 151
= 52675 1063
imp 52676 92
imp 7578 52677
imp 52678 92
subst 52679 733 217 5550 5550
mp 52516 52674 52680
mp 52510 5550 52681
intro 52682
gen 52683
mp 52489 52506 52684
intro 52685
dne 52686
intro 52687
intro 52688
gen 52689
gen 52690
gen 52691
gen 52692
gen 52693
gen 52694
mp 786 52486 52695
intro 52696
s 47346
+ 52698 0
= 52699 47346
imp 52700 92
all 52701
imp 52702 92
spec 205 740 5550
+ 47355 0
= 52705 47346
imp 52706 92
all 52707
imp 52708 92
= 52699 47355
imp 52710 92
all 52711
imp 52712 92
+ 40424 733
s 52714
+ 52715 0
+ 5393 151
= 52716 52717
imp 52718 92
all 52719
imp 52720 92
+ 52717 0
= 52722 8
imp 52723 92
all 52724
imp 52725 92
= 52716 8
imp 52727 92
all 52728
imp 52729 92
imp 52726 52730
imp 52721 52731
* 1658 151
+ 52733 1056
s 52734
+ 52735 0
= 52736 20
imp 52737 92
all 52738
imp 52739 92
= 52736 8
imp 52741 92
all 52742
imp 52743 92
imp 132 52744
imp 52740 52745
all 52746
s 740
spec 149 52748 5550
spec 52747 743 52749
spec 52732 740 52750
+ 16633 734
+ 52752 0
= 52753 47355
imp 52754 92
all 52755
imp 52756 92
= 52699 52752
imp 52758 92
all 52759
imp 52760 92
+ 40424 1307
= 52716 52762
imp 52763 92
all 52764
imp 52765 92
+ 52762 0
= 52767 8
imp 52768 92
all 52769
imp 52770 92
imp 52771 52730
imp 52766 52772
+ 739 447
spec 52747 52774 52749
spec 52773 743 52775
+ 16633 447
+ 52777 0
= 52778 52752
imp 52779 92
all 52780
imp 52781 92
= 52699 52777
imp 52783 92
all 52784
imp 52785 92
+ 40424 734
= 52716 52787
imp 52788 92
all 52789
imp 52790 92
+ 52787 0
= 52792 8
imp 52793 92
all 52794
imp 52795 92
imp 52796 52730
imp 52791 52797
+ 739 261
spec 52747 52799 52749
spec 52798 52774 52800
= 52748 52799
= 52698 0
imp 52803 52730
spec 134 52748 5550
spec 52804 52799 52805
= 0 52777
addS 739 136
law 52808
refl 52799
law 52810
subst 52807 52799 52748 52809 52811
mp 52802 52806 52812
mp 52786 52801 52813
+ 16633 0
= 52815 16633
imp 52816 92
all 52817
imp 52818 92
+ 40424 0
= 52820 40424
imp 52821 92
all 52822
imp 52823 92
+ 40424 8
= 52792 52825
imp 52826 92
all 52827
imp 52828 92
imp 7578 52829
imp 52824 52830
+ 52733 0
= 52832 52733
imp 52833 92
all 52834
imp 52835 92
+ 52733 20
+ 52837 0
+ 52733 8
= 52838 52839
imp 52840 92
all 52841
imp 52842 92
imp 132 52843
imp 52836 52844
all 52845
+ 44554 0
= 52847 136
imp 52848 92
all 52849
imp 52850 92
+ 44554 20
+ 52852 0
= 52853 159
imp 52854 92
all 52855
imp 52856 92
imp 132 52857
imp 52851 52858
all 52859
all 52860
spec 168 739 5550
spec 52861 739 52862
spec 52846 261 52863
spec 52831 447 52864
spec 110 739 5550
mp 52819 52865 52866
mp 738 52867 5550
mp 52782 52814 52868
mp 52761 52776 52869
+ 1448 0
= 52871 47355
imp 52872 92
all 52873
imp 52874 92
= 52753 1448
imp 52876 92
all 52877
imp 52878 92
= 52767 5393
imp 52880 92
all 52881
imp 52882 92
+ 5393 0
= 52884 8
imp 52885 92
all 52886
imp 52887 92
imp 52888 52771
imp 52883 52889
+ 52733 1658
+ 52891 0
= 52892 20
imp 52893 92
all 52894
imp 52895 92
= 52892 8
imp 52897 92
all 52898
imp 52899 92
imp 132 52900
imp 52896 52901
all 52902
spec 149 52774 5550
spec 52903 742 52904
spec 52890 743 52905
* 734 192
+ 52907 0
= 52908 1448
imp 52909 92
all 52910
imp 52911 92
= 52753 52907
imp 52913 92
all 52914
imp 52915 92
* 1307 261
= 52767 52917
imp 52918 92
all 52919
imp 52920 92
+ 52917 0
= 52922 8
imp 52923 92
all 52924
imp 52925 92
imp 52926 52771
imp 52921 52927
* 447 9
spec 52903 52929 52904
spec 52928 742 52930
= 52774 52929
= 52752 0
imp 52933 52771
spec 134 52774 5550
spec 52934 52929 52935
= 0 52907
mulS 447 8
law 52938
refl 52929
law 52940
subst 52937 52929 52774 52939 52941
mp 52932 52936 52942
mp 52916 52931 52943
= 52922 1693
imp 52945 92
all 52946
imp 52947 92
imp 5544 52948
imp 23634 52949
= 1882 1658
imp 52951 92
all 52952
imp 52953 92
+ 35130 0
= 52955 1659
imp 52956 92
all 52957
imp 52958 92
imp 132 52959
imp 52954 52960
all 52961
+ 7682 0
= 52963 172
imp 52964 92
all 52965
imp 52966 92
imp 132 52967
imp 31366 52968
all 52969
all 52970
spec 181 447 5550
spec 52971 447 52972
spec 52962 9 52973
spec 52950 0 52974
mp 23623 52975 43543
mp 210 52976 5550
mp 52912 52944 52977
mp 52879 52906 52978
= 743 743
spec 52873 20 5550
mp 52980 52981 47447
intro 52982
mp 52875 52979 52983
mp 52757 52870 52984
mp 52713 52751 52985
= 743 740
= 47355 0
imp 52988 52726
spec 134 743 5550
spec 52989 740 52990
= 0 47346
refl 740
law 52993
subst 52992 740 733 5550 52994
subst 52988 733 740 52995 5550
mp 52987 52991 52996
mp 52709 52986 52997
mp 52703 52704 52998
intro 52999
imp 228 92
spec 352 8 14281
mp 53001 53002 5550
mp 210 53000 53003
intro 53004
dne 53005
intro 53006
intro 53007
intro 53008
gen 53009
gen 53010
gen 53011
gen 53012
gen 53013
gen 53014
mp 753 52697 53015
intro 53016
spec 237 54 20108
spec 607 54 12104
mp 725 5550 5550
intro 53020
intro 53021
mp 727 5550 53022
intro 53023
dne 53024
mp 711 53025 9041
mp 715 5550 5550
intro 53027
intro 53028
mp 723 53026 53029
intro 53030
dne 53031
mp 715 53019 53032
mp 11509 53018 53033
mp 511 53034 20139
intro 53035
intro 53036
gen 53037
gen 53038
mp 732 53017 53039
intro 53040
= 616 151
imp 53042 92
imp 615 53043
imp 53044 92
imp 53045 92
all 53046
imp 53047 92
imp 53048 92
all 53049
imp 53050 92
imp 511 53051
spec 628 8 5550
spec 53052 0 53053
mp 511 53054 20139
imp 682 92
all 53056
imp 53057 92
imp 18310 92
all 53059
imp 53060 92
spec 53059 0 5550
imp 645 18310
imp 773 18341
all 53064
imp 52231 18367
all 53066
all 53067
spec 686 136 5550
spec 53068 20 53069
spec 53065 8 53070
spec 53063 0 53071
mp 620 53072 5550
mp 682 53062 53073
intro 53074
mp 53061 5550 53075
intro 53076
gen 53077
mp 622 5550 53078
intro 53079
dne 53080
mp 53058 5550 53081
intro 53082
gen 53083
mp 625 53055 53084
intro 53085
dne 53086
mp 703 5550 53087
intro 53088
= 8 8
imp 215 53090
+ 62 20
= 53092 20
imp 53093 92
all 53094
imp 53095 92
imp 53096 92
imp 210 53097
imp 53098 92
imp 511 53099
imp 53100 92
imp 53091 53101
imp 53102 92
spec 701 8 5550
intro 11713
mp 53091 5550 53105
spec 12583 0 12584
mp 511 53107 5550
mp 12581 53108 16786
intro 53109
dne 53110
intro 53111
mp 53100 53106 53112
intro 53113
mp 53103 53104 53114
intro 53115
mp 703 5550 53116
intro 53117
mp 216 53089 53118
intro 53119
dne 53120
gen 53121
gen 53122
mp 705 53041 53123
intro 53124
imp 210 511
imp 51741 53126
spec 9037 217 9038
spec 53127 20 53128
spec 52495 0 52496
mp 115 53130 16852
mp 259 53129 53131
mp 619 5550 17913
intro 53133
dne 53134
mp 615 53132 53135
mp 635 12585 53136
mp 12580 53137 12596
intro 53138
dne 53139
intro 53140
mp 669 5550 53141
mp 615 5550 53135
spec 673 8 5550
mp 619 5550 52246
intro 53145
dne 53146
mp 617 53144 53147
intro 53148
mp 675 53143 53149
intro 53150
intro 53151
mp 679 53142 53152
intro 53153
intro 53154
gen 53155
gen 53156
gen 53157
gen 53158
mp 687 53125 53159
intro 53160
imp 18230 92
imp 4638 215
imp 773 92
all 53164
imp 53165 92
imp 920 53166
imp 53167 92
imp 53163 53168
imp 53169 92
imp 53170 92
all 53171
imp 53172 92
spec 53171 8 5550
imp 645 52221
imp 773 18329
all 53176
imp 52231 18355
all 53178
all 53179
spec 656 136 5550
spec 53180 20 53181
spec 53177 8 53182
spec 53175 0 53183
mp 620 53184 5550
mp 652 53174 53185
intro 53186
mp 53173 5550 53187
intro 53188
gen 53189
mp 622 5550 53190
intro 53191
dne 53192
mp 53162 5550 53193
intro 53194
gen 53195
mp 625 53055 53196
intro 53197
dne 53198
mp 665 5550 53199
intro 53200
imp 215 1594
+ 16906 0
= 53203 20
imp 53204 92
imp 351 53205
imp 53206 92
imp 53207 92
all 53208
imp 53209 92
imp 511 53210
imp 53211 92
imp 53202 53212
imp 53213 92
spec 663 1 5550
mp 53202 5550 37095
mp 53211 53216 53112
intro 53217
mp 53214 53215 53218
intro 53219
mp 665 5550 53220
intro 53221
mp 216 53201 53222
intro 53223
dne 53224
gen 53225
gen 53226
mp 667 53161 53227
intro 53228
mp 631 5550 53141
spec 646 0 5550
mp 620 53231 5550
intro 53232
intro 53233
mp 649 53230 53234
intro 53235
intro 53236
gen 53237
gen 53238
gen 53239
gen 53240
mp 657 53229 53241
intro 53242
imp 18224 92
all 53244
imp 53245 92
imp 18237 92
all 53247
imp 53248 92
+ 2137 8
= 53250 151
imp 53251 92
all 53252
imp 53253 92
imp 53254 92
imp 16820 53255
imp 53256 92
imp 53257 92
all 53258
spec 278 0 5550
spec 277 20 53260
+ 3092 0
= 53262 733
imp 53263 92
imp 12103 53264
imp 53265 92
imp 53266 92
all 53267
imp 53268 92
imp 53269 92
all 53270
imp 53271 92
+ 739 0
= 53273 1056
imp 53274 92
imp 49521 53275
imp 53276 92
imp 53277 92
all 53278
imp 53279 92
imp 53280 92
all 53281
imp 53282 92
spec 53281 0 5550
imp 1105 53252
imp 53285 92
spec 53267 8 5550
mp 53251 47491 5550
intro 53288
mp 53286 53287 53289
intro 53290
mp 53269 53284 53291
intro 53292
mp 53283 5550 53293
intro 53294
gen 53295
mp 53253 5550 53296
intro 53297
dne 53298
intro 53299
mp 53254 5550 5550
intro 53301
intro 53302
mp 53256 5550 53303
intro 53304
dne 53305
mp 53254 53300 53306
intro 53307
mp 16820 5550 5550
intro 53309
intro 53310
mp 53256 5550 53311
intro 53312
dne 53313
mp 16820 53308 53314
intro 53315
mp 53257 53316 5550
mp 53272 5550 53317
intro 53318
gen 53319
mp 53259 53261 53320
intro 53321
dne 53322
subst 53249 217 8 50889 53323
mp 53246 5550 53324
intro 53325
gen 53326
mp 220 50873 53327
intro 53328
dne 53329
intro 53330
gen 53331
gen 53332
mp 629 53243 53333
intro 53334
mp 216 38430 53110
intro 53336
gen 53337
mp 611 53335 53338
intro 53339
+ 16222 0
= 53341 16218
imp 53342 92
all 53343
imp 53344 92
= 16340 21
imp 53346 92
all 53347
imp 53348 92
imp 53349 4911
all 53350
spec 190 8 5550
spec 53351 0 53352
spec 188 54 53353
= 193 16218
imp 53355 92
all 53356
imp 53357 92
= 53341 192
imp 53359 92
all 53360
imp 53361 92
+ 12258 0
= 53363 261
imp 53364 92
all 53365
imp 53366 92
= 53363 8
imp 53368 92
all 53369
imp 53370 92
imp 5544 53371
imp 53367 53372
+ 3546 0
= 53374 20
imp 53375 92
all 53376
imp 53377 92
= 53374 8
imp 53379 92
all 53380
imp 53381 92
imp 132 53382
imp 53378 53383
all 53384
spec 149 16218 5550
spec 53385 9 53386
spec 53373 21867 53387
= 16218 9
imp 16224 53371
spec 134 16218 5550
spec 53390 9 53391
refl 9
law 53393
subst 51747 9 12310 16240 53394
subst 16224 12310 9 53395 16221
mp 53389 53392 53396
mp 53362 53388 53397
= 10 16218
imp 53399 92
all 53400
imp 53401 92
imp 210 5544
imp 52530 53403
spec 24445 217 24446
spec 53404 21867 53405
mp 197 53406 5550
= 217 21867
imp 21990 210
spec 134 217 5550
spec 53409 21867 53410
subst 21993 21867 255 21992 22006
subst 21990 255 21867 53412 22008
mp 53408 53411 53413
mp 53402 53407 53414
mp 53358 53398 53415
mp 53345 53354 53416
intro 53417
gen 53418
gen 53419
mp 609 53340 53420
intro 53421
imp 599 92
imp 11509 53423
imp 420 53424
all 53425
= 4065 27672
imp 53427 92
all 53428
imp 53429 92
= 4065 362
imp 53431 92
all 53432
imp 53433 92
imp 228 53423
imp 420 53435
all 53436
imp 53437 606
imp 53434 53438
imp 595 53439
spec 590 315 5550
spec 53440 54 53441
= 21817 315
spec 593 1 5550
subst 600 315 21821 21839 22181
subst 21820 21821 315 53445 21854
mp 53443 53444 53446
intro 53447
mp 595 53442 53448
+ 3710 54
= 53450 27672
spec 53428 54 5550
= 53450 0
= 0 27672
subst 53454 27672 24649 27702 27699
= 53450 21867
refl 53450
law 53457
subst 53456 3710 24648 24708 53458
subst 53453 24652 24649 24670 53459
subst 53453 24649 27672 53455 53460
mp 53451 53452 53461
intro 53462
mp 53430 53449 53463
mp 420 11511 5550
mp 11509 53465 5550
mp 320 9505 53466
intro 53467
intro 53468
intro 53469
gen 53470
mp 53426 53464 53471
mp 606 53422 53472
intro 53473
= 368 151
imp 53475 92
all 53476
imp 53477 92
= 448 362
imp 53479 92
all 53480
imp 53481 92
imp 53482 92
imp 53478 53483
imp 53484 92
imp 53485 132
all 53486
imp 53487 576
imp 420 53488
all 53489
imp 53490 92
imp 441 53491
imp 53492 92
imp 586 53493
imp 53493 586
imp 53495 92
imp 53494 53496
spec 570 8 5550
mp 53495 5550 5550
intro 53499
intro 53500
mp 53497 53498 53501
intro 53502
dne 53503
imp 887 20161
imp 420 53505
spec 53506 0 5550
mp 420 53507 5550
imp 5544 92
imp 53509 887
spec 357 8 5550
spec 53510 0 53511
imp 53485 92
all 53513
spec 409 20 5550
spec 205 136 5550
* 261 261
+ 53517 0
= 53518 151
imp 53519 92
all 53520
imp 53521 92
= 448 53517
imp 53523 92
all 53524
imp 53525 92
* 447 447
= 1622 53527
imp 53528 92
all 53529
imp 53530 92
+ 53527 0
= 53532 8
imp 53533 92
all 53534
imp 53535 92
imp 53536 7578
imp 53531 53537
* 192 192
spec 23720 53539 23721
spec 53538 136 53540
mp 53526 53541 5550
= 53518 359
imp 53543 92
all 53544
imp 53545 92
= 53532 535
imp 53547 92
all 53548
imp 53549 92
= 536 8
imp 53551 92
all 53552
imp 53553 92
imp 53554 53536
imp 53550 53555
* 734 734
+ 53557 0
= 53558 20
imp 53559 92
all 53560
imp 53561 92
= 53558 8
imp 53563 92
all 53564
imp 53565 92
imp 132 53566
imp 53562 53567
all 53568
spec 149 53539 5550
spec 53569 11464 53570
spec 53556 136 53571
= 53532 72
imp 53573 92
all 53574
imp 53575 92
imp 7568 53576
imp 2763 53577
= 52815 172
imp 53579 92
all 53580
imp 53581 92
imp 132 53582
imp 37771 53583
all 53584
= 52884 172
imp 53586 92
all 53587
imp 53588 92
imp 132 53589
imp 23403 53590
all 53591
all 53592
spec 181 192 5550
spec 53593 0 53594
spec 53585 192 53595
spec 53578 0 53596
imp 145 7568
imp 452 53598
spec 7581 8 7582
spec 53599 0 53600
mp 2451 53601 5550
= 368 733
imp 53603 92
all 53604
imp 53605 92
= 1622 362
imp 53607 92
all 53608
imp 53609 92
imp 53610 92
imp 53606 53611
imp 53612 92
imp 53613 145
spec 53614 0 5550
mp 53485 53615 5550
mp 132 53602 53616
mp 5544 53597 53617
mp 5544 53618 53617
mp 53546 53572 53619
mp 53478 5550 5550
intro 53621
intro 53622
mp 53484 5550 53623
intro 53624
dne 53625
mp 53478 53620 53626
mp 53522 53542 53627
mp 39072 53516 53628
mp 92 5550 53629
intro 53630
gen 53631
mp 53514 53515 53632
intro 53633
dne 53634
intro 53635
mp 355 53512 53636
mp 228 53508 53637
mp 575 53638 5550
intro 53639
intro 53640
intro 53641
gen 53642
mp 53490 9518 53643
intro 53644
mp 53493 53504 53645
intro 53646
intro 53647
intro 53648
gen 53649
gen 53650
mp 591 53474 53651
intro 53652
mp 420 5550 11517
imp 552 92
all 53655
spec 409 8 5550
imp 5544 432
imp 4792 53658
imp 4458 53659
spec 445 8 5550
spec 53660 20 53661
mp 16962 53662 5550
mp 441 53663 5550
spec 53404 20 53405
spec 47624 0 47625
imp 53485 145
spec 53667 0 5550
mp 552 53668 5550
mp 132 53666 53669
mp 197 53665 53670
imp 53485 639
spec 481 20 5550
mp 4792 53673 12593
spec 53672 0 53674
mp 552 53675 5550
mp 615 53671 53676
mp 1258 53664 53677
mp 4798 53678 5550
mp 92 5550 53679
intro 53680
gen 53681
mp 53656 53657 53682
intro 53683
dne 53684
intro 53685
intro 53686
intro 53687
gen 53688
mp 562 53654 53689
intro 53690
intro 53691
mp 566 5550 53692
mp 420 20132 5550
mp 432 53694 5550
imp 53613 132
all 53696
imp 53697 20161
imp 420 53698
spec 53699 0 5550
spec 506 0 5550
spec 505 20 53701
= 67 20
spec 573 8 5550
= 12792 0
subst 53705 62 20 5550 17204
mp 53703 53704 53706
intro 53707
mp 575 53702 53708
mp 4792 12587 5550
mp 635 12585 53710
mp 12580 53711 12596
intro 53712
mp 4689 53709 53713
mp 215 53714 16919
intro 53715
mp 12582 16901 53716
mp 511 20136 53717
imp 5544 776
spec 213 8 5550
spec 53719 20 53720
mp 1258 53721 5550
subst 17838 54 0 16730 34904
subst 16914 62 8 53723 16911
subst 775 62 20 5550 53724
mp 4639 53722 53725
intro 53726
mp 325 53727 20143
intro 53728
mp 12878 53718 53729
mp 420 53700 53730
= 536 151
imp 53732 92
all 53733
imp 53734 92
+ 3707 0
= 53736 733
imp 53737 92
all 53738
imp 53739 92
imp 53740 53614
= 536 1056
imp 53742 92
all 53743
imp 53744 92
= 368 1056
imp 53746 92
all 53747
imp 53748 92
= 2910 362
imp 53750 92
all 53751
imp 53752 92
imp 53753 92
imp 53749 53754
imp 53755 92
imp 53756 132
imp 53745 53757
all 53758
spec 556 136 5550
spec 53759 8 53760
spec 53741 0 53761
all 643
imp 53763 92
= 536 640
imp 53765 92
all 53766
imp 53767 92
= 53736 758
imp 53769 92
all 53770
imp 53771 92
= 52210 8
imp 53773 92
all 53774
imp 53775 92
= 53736 8
imp 53777 92
all 53778
imp 53779 92
imp 53776 53780
imp 53772 53781
+ 12506 0
= 53783 20
imp 53784 92
all 53785
imp 53786 92
= 53783 8
imp 53788 92
all 53789
imp 53790 92
imp 132 53791
imp 53787 53792
all 53793
spec 149 359 5550
spec 53794 72 53795
spec 53782 136 53796
= 53736 768
imp 53798 92
all 53799
imp 53800 92
imp 145 53801
imp 2486 53802
= 171 4534
imp 53804 92
all 53805
imp 53806 92
imp 132 53807
imp 2186 53808
all 53809
= 18318 172
imp 53811 92
all 53812
imp 53813 92
imp 132 53814
imp 30288 53815
all 53816
all 53817
spec 181 8 5550
spec 53818 20 53819
spec 53810 8 53820
spec 53803 8 53821
mp 935 53822 33415
mp 11366 53823 12054
mp 53768 53797 53824
imp 14112 53776
spec 134 72 5550
spec 53826 136 53827
mp 5042 53828 5550
mp 53764 53825 53829
mp 53735 53762 53830
mp 53485 53831 5550
intro 53832
gen 53833
mp 53487 53731 53834
mp 575 53835 53708
mp 92 5550 53836
intro 53837
all 53667
spec 53699 8 5550
mp 441 53840 5550
= 53736 151
imp 53842 92
all 53843
imp 53844 92
= 53783 733
imp 53846 92
all 53847
imp 53848 92
imp 53613 1154
imp 53849 53850
spec 53759 20 53760
spec 53851 0 53852
= 53736 640
imp 53854 92
all 53855
imp 53856 92
= 53783 758
imp 53858 92
all 53859
imp 53860 92
imp 53776 53791
imp 53861 53862
+ 48679 0
= 53864 20
imp 53865 92
all 53866
imp 53867 92
= 53864 8
imp 53869 92
all 53870
imp 53871 92
imp 132 53872
imp 53868 53873
all 53874
spec 149 535 5550
spec 53875 72 53876
spec 53863 136 53877
= 53783 768
imp 53879 92
all 53880
imp 53881 92
imp 1154 53882
imp 9325 53883
all 27161
= 1889 136
imp 53886 92
all 53887
imp 53888 92
= 19854 172
imp 53890 92
all 53891
imp 53892 92
imp 132 53893
imp 53889 53894
all 53895
all 53896
spec 181 20 5550
spec 53897 20 53898
spec 53885 20 53899
spec 53884 8 53900
mp 5650 53901 9031
mp 141 53902 5550
mp 53857 53878 53903
mp 53764 53904 53829
mp 53845 53853 53905
mp 53485 53906 5550
intro 53907
gen 53908
mp 53839 53841 53909
mp 16962 53910 5550
mp 92 5550 53911
intro 53912
mp 224 53838 53913
intro 53914
dne 53915
mp 92 5550 53916
intro 53917
gen 53918
mp 423 5550 53919
intro 53920
dne 53921
intro 53922
mp 351 53923 20193
intro 53924
mp 420 53925 20198
intro 53926
mp 525 53927 20206
intro 53928
mp 424 53929 20211
intro 53930
mp 528 53931 5550
mp 92 5550 53932
intro 53933
gen 53934
mp 530 53695 53935
intro 53936
dne 53937
intro 53938
dne 53939
intro 53940
mp 562 5550 5550
intro 53942
intro 53943
mp 564 5550 53944
intro 53945
dne 53946
mp 562 53941 53947
intro 53948
mp 564 5550 11514
intro 53950
dne 53951
mp 420 53949 53952
intro 53953
mp 565 53954 5550
intro 53955
mp 567 53693 53956
intro 53957
gen 53958
mp 571 53653 53959
intro 53960
spec 357 0 5550
spec 356 8 53962
+ 362 0
= 53964 136
imp 53965 92
all 53966
imp 53967 92
= 448 53539
imp 53969 92
all 53970
imp 53971 92
+ 53539 0
= 53973 8
imp 53974 92
all 53975
imp 53976 92
imp 53977 7568
imp 53972 53978
spec 7581 50902 7582
spec 53979 20 53980
mp 549 5550 5550
intro 53982
intro 53983
mp 551 5550 53984
intro 53985
dne 53986
mp 549 53981 53987
= 53964 535
imp 53989 92
all 53990
imp 53991 92
= 53973 3707
imp 53993 92
all 53994
imp 53995 92
imp 53780 53977
imp 53996 53997
= 53518 20
imp 53999 92
all 54000
imp 54001 92
= 53518 8
imp 54003 92
all 54004
imp 54005 92
imp 132 54006
imp 54002 54007
all 54008
spec 149 50902 5550
spec 54009 359 54010
spec 53998 20 54011
= 53973 172
imp 54013 92
all 54014
imp 54015 92
imp 210 54016
imp 1258 54017
+ 12225 0
= 54019 768
imp 54020 92
all 54021
imp 54022 92
imp 132 54023
imp 2627 54024
all 54025
+ 16619 0
= 54027 172
imp 54028 92
all 54029
imp 54030 92
imp 132 54031
imp 452 54032
all 54033
all 54034
spec 181 217 5550
spec 54035 8 54036
spec 54026 217 54037
spec 54018 8 54038
mp 351 54039 5550
mp 351 54040 5550
mp 53992 54012 54041
mp 540 54042 5550
mp 53968 53988 54043
mp 11782 11783 54044
intro 54045
mp 523 53963 54046
intro 54047
intro 54048
gen 54049
gen 54050
gen 54051
mp 557 53961 54052
intro 54053
spec 494 0 5550
mp 420 54055 5550
mp 432 54056 5550
imp 615 92
imp 420 54058
imp 54059 92
imp 54060 92
imp 575 54061
imp 54062 92
imp 54063 92
all 54064
imp 54065 92
spec 54064 0 5550
spec 505 8 53701
mp 424 54068 5550
mp 441 12754 5550
mp 456 12752 54070
mp 12751 54071 12757
intro 54072
mp 503 54069 54073
mp 215 54074 16919
intro 54075
mp 12582 16901 54076
mp 511 20136 54077
mp 12878 54078 20145
mp 420 5550 54079
spec 233 8 12106
mp 503 16763 54073
mp 228 54081 54082
mp 483 54083 5550
mp 351 54080 54084
intro 54085
mp 525 17086 54086
intro 54087
mp 528 54067 54088
intro 54089
intro 54090
mp 483 5550 5550
intro 54092
intro 54093
mp 485 5550 54094
intro 54095
dne 54096
mp 483 54091 54097
intro 54098
mp 326 5550 5550
intro 54100
intro 54101
mp 485 5550 54102
intro 54103
dne 54104
mp 326 54099 54105
intro 54106
mp 486 5550 5550
intro 54108
intro 54109
mp 488 5550 54110
intro 54111
dne 54112
mp 486 54107 54113
intro 54114
mp 488 5550 17088
intro 54116
dne 54117
mp 424 54115 54118
intro 54119
mp 489 54120 5550
mp 54066 5550 54121
intro 54122
gen 54123
mp 491 54057 54124
intro 54125
dne 54126
intro 54127
intro 54128
gen 54129
mp 534 54054 54130
intro 54131
= 18217 20
imp 54133 92
all 54134
imp 54135 92
= 137 172
imp 54137 92
all 54138
imp 54139 92
= 152 170
imp 54141 92
all 54142
imp 54143 92
= 171 8
imp 54145 92
all 54146
imp 54147 92
imp 54148 1154
imp 54144 54149
spec 9752 73 9753
spec 54150 8 54151
= 152 768
imp 54153 92
all 54154
imp 54155 92
imp 511 54156
spec 517 20 5550
spec 54157 0 54158
mp 511 54159 20139
mp 54140 54152 54160
imp 18767 54148
spec 134 73 5550
spec 54162 8 54163
mp 411 54164 5550
mp 54136 54161 54165
intro 54166
= 172 670
subst 54168 0 1 5550 13434
subst 18767 14113 1 14115 54169
subst 775 73 1 54170 18780
mp 502 5550 54171
intro 54172
mp 216 54167 54173
mp 141 5550 54174
intro 54175
gen 54176
mp 413 5550 54177
intro 54178
dne 54179
intro 54180
intro 54181
gen 54182
gen 54183
mp 522 54132 54184
intro 54185
= 137 12236
imp 54187 92
all 54188
imp 54189 92
imp 24619 145
imp 54190 54191
spec 5549 3394 5551
spec 54192 62 54193
= 8 3394
spec 31949 3394 31950
= 0 12234
refl 3394
law 54198
subst 54197 3394 8 34904 54199
mp 54195 54196 54200
mp 24577 54194 54201
= 24611 172
imp 54203 92
all 54204
imp 54205 92
imp 511 54206
imp 5650 54207
= 171 768
imp 54209 92
all 54210
imp 54211 92
imp 132 54212
imp 9325 54213
all 54214
spec 53818 8 53819
spec 54215 54 54216
spec 54208 0 54217
mp 11366 54218 12054
mp 511 54219 5550
mp 24629 54202 54220
intro 54221
gen 54222
gen 54223
mp 518 54186 54224
intro 54225
mp 215 5550 16791
intro 54227
intro 54228
intro 54229
gen 54230
gen 54231
mp 507 54226 54232
intro 54233
subst 35032 51 8 5550 35035
subst 775 51 1 35033 54235
mp 502 5550 54236
intro 54237
gen 54238
mp 498 5550 54239
intro 54240
dne 54241
intro 54242
gen 54243
mp 501 54234 54244
intro 54245
imp 580 92
imp 54247 92
imp 326 54248
imp 54249 92
imp 54250 92
imp 575 54251
imp 54252 92
imp 54253 92
all 54254
imp 54255 92
spec 54254 0 5550
mp 483 54100 5550
intro 54258
mp 486 17086 54259
intro 54260
mp 489 54257 54261
intro 54262
mp 54256 5550 54263
intro 54264
dne 54265
intro 54266
intro 54267
gen 54268
mp 428 11512 54269
intro 54270
mp 431 5550 54271
intro 54272
dne 54273
intro 54274
intro 54275
gen 54276
mp 495 54246 54277
intro 54278
imp 552 615
imp 4792 54280
spec 478 8 5550
spec 54281 0 54282
mp 441 54283 5550
mp 387 54284 5550
intro 54285
gen 54286
intro 54287
gen 54288
mp 482 54279 54289
intro 54290
imp 891 615
spec 353 8 5550
spec 54292 0 54293
= 536 20
imp 54295 92
all 54296
imp 54297 92
= 193 535
imp 54299 92
all 54300
imp 54301 92
= 545 3707
imp 54303 92
all 54304
imp 54305 92
imp 53780 5544
imp 54306 54307
spec 24445 359 24446
spec 54308 8 54309
spec 474 8 5550
mp 441 54311 5550
mp 54302 54310 54312
= 536 359
imp 54314 92
all 54315
imp 54316 92
= 53736 535
imp 54318 92
all 54319
imp 54320 92
imp 53554 53780
imp 54321 54322
spec 53794 11464 53795
spec 54323 8 54324
= 53736 72
imp 54326 92
all 54327
imp 54328 92
imp 145 54329
imp 141 54330
spec 53818 0 53819
spec 179 8 54332
spec 54331 0 54333
mp 132 54334 5550
mp 132 54335 5550
mp 54317 54325 54336
mp 380 5550 5550
intro 54338
intro 54339
mp 386 5550 54340
intro 54341
dne 54342
mp 380 54337 54343
mp 54298 54313 54344
mp 39342 44782 54345
intro 54346
mp 224 54294 54347
intro 54348
intro 54349
gen 54350
gen 54351
mp 479 54291 54352
intro 54353
+ 810 0
= 54355 359
imp 54356 92
all 54357
imp 54358 92
= 10 810
imp 54360 92
all 54361
imp 54362 92
= 193 4036
imp 54364 92
all 54365
imp 54366 92
= 16877 8
imp 54368 92
all 54369
imp 54370 92
imp 54371 210
imp 54367 54372
s 58
spec 16847 54374 16848
spec 54373 11464 54375
= 217 54374
spec 53409 54374 53410
= 0 810
= 810 0
= 810 217
refl 54374
law 54382
subst 54381 58 0 16306 54383
subst 54380 217 21867 22007 54384
subst 54380 21867 255 21992 54385
subst 54379 54374 255 54386 54383
subst 21990 255 54374 54387 22008
mp 54377 54378 54388
mp 54363 54376 54389
= 16877 535
imp 54391 92
all 54392
imp 54393 92
imp 53554 54371
imp 54394 54395
+ 5182 0
= 54397 20
imp 54398 92
all 54399
imp 54400 92
= 54397 8
imp 54402 92
all 54403
imp 54404 92
imp 132 54405
imp 54401 54406
all 54407
spec 149 54374 5550
spec 54408 11464 54409
spec 54396 11464 54410
= 16877 72
imp 54412 92
all 54413
imp 54414 92
imp 132 54415
imp 456 54416
imp 441 54417
spec 16894 0 16895
spec 16893 0 54419
spec 54418 0 54420
mp 420 54421 5550
spec 9034 0 9039
mp 711 54423 12586
mp 420 54424 5550
mp 511 54422 54425
mp 110 54426 16924
mp 54359 54411 54427
= 359 0
imp 54429 53554
spec 134 11464 5550
spec 54430 11464 54431
mp 11468 54432 11471
mp 372 54428 54433
mp 54359 54390 54434
intro 54435
gen 54436
mp 475 54354 54437
intro 54438
= 458 16619
imp 54440 92
all 54441
imp 54442 92
= 1557 34776
imp 54444 92
all 54445
imp 54446 92
+ 34776 0
= 54448 8
imp 54449 92
all 54450
imp 54451 92
= 1557 8
imp 54453 92
all 54454
imp 54455 92
imp 54452 54456
imp 54447 54457
= 45029 20
imp 54459 92
all 54460
imp 54461 92
= 45029 8
imp 54463 92
all 54464
imp 54465 92
imp 132 54466
imp 54462 54467
all 54468
spec 149 22764 5550
spec 54469 3092 54470
spec 54458 73 54471
+ 170 54
+ 54473 0
= 54474 16619
imp 54475 92
all 54476
imp 54477 92
= 458 54473
imp 54479 92
all 54480
imp 54481 92
+ 1555 54
= 1557 54483
imp 54484 92
all 54485
imp 54486 92
+ 54483 0
= 54488 8
imp 54489 92
all 54490
imp 54491 92
imp 54492 54456
imp 54487 54493
+ 172 54
spec 54469 54495 54470
spec 54494 3092 54496
= 22764 54495
= 457 0
imp 54499 54456
spec 134 22764 5550
spec 54500 54495 54501
= 0 54473
= 54473 0
spec 50458 54 50459
= 54473 21867
refl 54495
law 54507
subst 54506 172 3362 12695 54508
subst 54504 49884 49758 54505 54509
subst 54503 54495 49758 54510 54508
+ 4721 54
= 0 54512
= 54512 0
+ 4721 1
s 54515
= 54516 217
add0 3362
law 54518
refl 49890
law 54520
subst 54517 49889 3362 54519 54521
addS 3362 1
law 54523
subst 54514 49890 51938 54522 54524
refl 49884
law 54526
subst 54513 49884 51938 54525 54527
= 457 217
refl 22764
law 54530
subst 54529 172 3362 12695 54531
subst 54499 51938 49884 54528 54532
subst 54499 49884 49758 54505 54533
subst 54499 49758 54495 54511 54534
mp 54498 54502 54535
mp 54482 54497 54536
+ 170 20
+ 54538 0
= 54539 16619
imp 54540 92
all 54541
imp 54542 92
= 54474 54538
imp 54544 92
all 54545
imp 54546 92
+ 1555 136
= 54488 54548
imp 54549 92
all 54550
imp 54551 92
+ 54548 0
= 54553 8
imp 54554 92
all 54555
imp 54556 92
imp 54557 54492
imp 54552 54558
+ 3629 54
+ 54560 0
= 54561 20
imp 54562 92
all 54563
imp 54564 92
= 54561 8
imp 54566 92
all 54567
imp 54568 92
imp 132 54569
imp 54565 54570
all 54571
+ 172 8
spec 149 54495 5550
spec 54572 54573 54574
spec 54559 3092 54575
= 171 170
imp 54577 92
all 54578
imp 54579 92
+ 1555 0
= 54581 1555
imp 54582 92
all 54583
imp 54584 92
+ 1555 8
= 54488 54586
imp 54587 92
all 54588
imp 54589 92
imp 511 54590
imp 54585 54591
+ 3629 0
= 54593 3629
imp 54594 92
all 54595
imp 54596 92
+ 3629 20
+ 54598 0
+ 3629 8
= 54599 54600
imp 54601 92
all 54602
imp 54603 92
imp 132 54604
imp 54597 54605
all 54606
+ 28371 0
= 54608 136
imp 54609 92
all 54610
imp 54611 92
+ 28371 20
+ 54613 0
= 54614 159
imp 54615 92
all 54616
imp 54617 92
imp 132 54618
imp 54612 54619
all 54620
all 54621
spec 168 172 5550
spec 54622 172 54623
spec 54607 54 54624
spec 54592 8 54625
spec 110 172 5550
mp 54580 54626 54627
mp 456 54628 5550
mp 54547 54576 54629
= 54573 3092
= 54538 0
imp 54632 54557
spec 134 54573 5550
spec 54633 3092 54634
= 0 16619
subst 54636 3092 34877 50713 50711
+ 3362 8
spec 50458 8 50459
= 54538 45
refl 54573
law 54641
subst 54640 172 3362 12695 54642
subst 54632 54638 34877 54639 54643
subst 54632 34877 3092 54637 54644
mp 54631 54635 54645
mp 54543 54630 54646
mp 54478 54537 54647
mp 54443 54472 54648
= 54448 768
imp 54650 92
all 54651
imp 54652 92
imp 145 54653
imp 2181 54654
= 52884 4534
imp 54656 92
all 54657
imp 54658 92
imp 132 54659
imp 2914 54660
all 54661
= 52955 172
imp 54663 92
all 54664
imp 54665 92
imp 132 54666
imp 23648 54667
all 54668
all 54669
spec 181 261 5550
spec 54670 20 54671
spec 54662 8 54672
spec 54655 0 54673
mp 452 54674 5550
mp 132 54675 5550
mp 54031 54649 54676
intro 54677
intro 54678
intro 54679
gen 54680
gen 54681
gen 54682
gen 54683
mp 469 54439 54684
intro 54685
imp 776 432
imp 4082 54687
imp 4458 54688
spec 436 8 5550
spec 54689 0 54690
mp 414 54691 5550
mp 441 12881 5550
mp 12876 54693 12883
intro 54694
mp 416 54692 54695
spec 53719 0 53720
mp 210 54697 5550
mp 211 54696 54698
intro 54699
intro 54700
intro 54701
gen 54702
gen 54703
mp 446 54686 54704
intro 54705
mp 416 12875 5550
mp 128 5550 54707
intro 54708
intro 54709
intro 54710
intro 54711
gen 54712
gen 54713
mp 437 54706 54714
intro 54715
= 368 192
imp 54717 92
all 54718
imp 54719 92
= 38773 362
imp 54721 92
all 54722
imp 54723 92
imp 54724 92
imp 54720 54725
imp 54726 92
imp 54727 92
all 54728
imp 54729 92
imp 409 54730
all 54731
= 368 1
imp 54733 92
all 54734
imp 54735 92
= 255 362
imp 54737 92
all 54738
imp 54739 92
imp 54740 92
imp 54736 54741
imp 54742 92
imp 54743 92
all 54744
imp 54745 92
ind 409
spec 54744 1 5550
mp 347 54748 5550
intro 54749
mp 54746 54747 54750
= 368 447
imp 54752 92
all 54753
imp 54754 92
= 2689 362
imp 54756 92
all 54757
imp 54758 92
imp 54759 92
imp 54755 54760
imp 54761 92
imp 54762 92
all 54763
imp 54764 92
imp 552 54765
spec 405 8 5550
spec 54766 0 54767
mp 387 54768 5550
mp 403 5550 54769
intro 54770
gen 54771
mp 408 5550 54772
intro 54773
dne 54774
intro 54775
gen 54776
mp 54732 54751 54777
mp 410 54716 54778
intro 54779
= 53964 192
imp 54781 92
all 54782
imp 54783 92
* 21433 21433
= 38773 54785
imp 54786 92
all 54787
imp 54788 92
imp 54789 92
imp 54784 54790
imp 54791 92
spec 401 217 5550
* 831 831
= 10 54794
imp 54795 92
all 54796
imp 54797 92
imp 54798 92
imp 53977 54799
imp 54800 92
= 11 53539
imp 54802 92
all 54803
imp 54804 92
imp 54805 51272
imp 53977 54806
spec 238 50902 5550
spec 54807 9 54808
imp 38836 92
imp 54810 11409
spec 357 9 5550
spec 54811 50902 54812
mp 54725 54813 5550
mp 54784 54809 54814
mp 384 5550 5550
intro 54816
intro 54817
mp 386 5550 54818
intro 54819
dne 54820
mp 384 54815 54821
spec 375 217 5550
subst 54801 50902 9 54822 54823
mp 54792 54793 54824
intro 54825
mp 403 5550 54826
intro 54827
spec 401 0 5550
imp 145 53554
imp 540 54830
= 53736 20
imp 54832 92
all 54833
imp 54834 92
imp 132 53780
imp 54835 54836
all 54837
spec 149 11464 5550
spec 54838 8 54839
spec 54831 9 54840
mp 380 54841 54343
mp 5536 54842 5554
mp 54720 5550 54843
mp 54724 54844 5550
intro 54845
mp 54727 54829 54846
intro 54847
mp 403 5550 54848
intro 54849
mp 54725 54828 54850
intro 54851
dne 54852
intro 54853
gen 54854
gen 54855
mp 406 54780 54856
intro 54857
spec 110 11464 5550
mp 372 5550 54859
spec 366 0 5550
mp 366 54860 54861
intro 54862
gen 54863
mp 376 54858 54864
intro 54865
s 11464
+ 54867 4181
= 54868 50902
spec 364 4181 5550
+ 360 22021
= 54871 0
= 0 362
subst 54873 50902 51088 51337 51334
+ 51525 4181
+ 54 359
+ 54876 22021
= 54877 0
+ 11464 4181
+ 54 54879
+ 359 22021
+ 54 54881
= 54882 255
= 54881 0
+ 11464 0
+ 0 54885
+ 359 8
+ 8 54887
= 54888 11
spec 51533 0 51534
refl 54886
law 54891
subst 54889 54885 51086 54890 54892
spec 51119 0 51120
subst 54884 54886 51087 54893 54894
refl 54880
law 54896
subst 54883 54879 51087 54895 54897
+ 54876 0
= 54899 50955
spec 21982 11464 21983
spec 54900 4181 54901
subst 54878 54880 51088 54898 54902
+ 0 22021
= 54871 54904
= 360 0
= 0 51530
= 51530 0
+ 11464 1
s 54909
+ 359 1
s 54911
= 54912 217
add0 11464
law 54914
refl 54910
law 54916
subst 54913 54909 11464 54915 54917
addS 11464 1
law 54919
subst 54908 54910 54867 54918 54920
refl 51528
law 54922
subst 54907 51528 54867 54921 54923
subst 54906 51528 51525 51535 54924
refl 54868
law 54926
subst 54905 54867 51525 54925 54927
subst 54872 54875 51088 54903 54928
subst 54872 51088 50902 54874 54929
mp 54869 54870 54930
intro 54931
gen 54932
mp 367 54866 54933
intro 54934
mp 210 5550 53003
intro 54936
dne 54937
intro 54938
gen 54939
gen 54940
mp 358 54935 54941
intro 54942
mp 228 54081 19946
subst 425 0 8 5550 10059
mp 128 31951 54945
mp 132 5550 54946
intro 54947
mp 483 54944 54948
intro 54949
gen 54950
gen 54951
mp 354 54943 54952
intro 54953
+ 334 1
= 54955 1
spec 337 1 5550
= 54955 0
+ 1 1
= 54955 2
mul0 1
law 54961
refl 54955
law 54963
subst 54960 334 1 54962 54964
subst 54958 54959 1 39294 54965
mp 54956 54957 54966
intro 54967
mp 339 5550 54968
= 21826 340
spec 342 1 5550
= 21826 0
subst 54972 54 340 51883 21830
mp 54970 54971 54973
intro 54974
mp 344 54969 54975
intro 54976
mp 347 54954 54977
intro 54978
mp 320 5550 5550
intro 54980
intro 54981
mp 331 5550 54982
intro 54983
dne 54984
mp 320 9505 54985
intro 54986
mp 333 54979 54987
intro 54988
imp 294 92
all 54990
= 47174 20
imp 54992 92
all 54993
imp 54994 92
imp 54995 92
imp 1135 54996
imp 54997 92
imp 54998 92
all 54999
imp 55000 92
* 217 8
spec 278 55002 5550
spec 55001 20 55003
imp 1143 92
all 55005
imp 55006 92
spec 55005 0 5550
imp 47181 1143
* 937 0
+ 55010 8
= 55011 1056
imp 55012 92
all 55013
imp 55014 92
imp 55015 92
imp 11377 55016
imp 55017 92
imp 55018 11386
all 55019
= 287 1063
imp 55021 92
all 55022
imp 55023 92
imp 55024 92
imp 285 55025
imp 55026 92
= 1063 296
imp 55028 92
all 55029
imp 55030 92
imp 55031 92
imp 285 55032
imp 55033 92
imp 55027 55034
all 55035
all 55036
spec 307 136 5550
spec 55037 20 55038
spec 55020 8 55039
spec 55009 0 55040
mp 294 55041 5550
mp 303 55008 55042
intro 55043
mp 55007 5550 55044
intro 55045
gen 55046
mp 54991 55004 55047
intro 55048
dne 55049
gen 55050
gen 55051
gen 55052
mp 314 54989 55053
intro 55054
mp 293 5550 47297
intro 55056
dne 55057
mp 285 5550 55058
mp 291 5550 5550
intro 55060
intro 55061
mp 293 5550 55062
intro 55063
dne 55064
spec 1012 0 5550
= 0 47310
subst 55067 287 151 5550 47318
subst 22424 287 296 47319 55068
mp 297 55066 55069
intro 55070
mp 1014 5550 55071
intro 55072
gen 55073
mp 290 55065 55074
intro 55075
dne 55076
mp 300 55059 55077
intro 55078
intro 55079
gen 55080
gen 55081
gen 55082
gen 55083
mp 308 55055 55084
intro 55085
= 267 192
imp 55087 92
all 55088
imp 55089 92
imp 55090 92
imp 265 55091
imp 55092 92
imp 55093 92
all 55094
imp 55095 92
imp 277 55096
all 55097
= 53250 1
imp 55099 92
all 55100
imp 55101 92
imp 55102 92
imp 16820 55103
imp 55104 92
imp 55105 92
all 55106
imp 55107 92
ind 277
+ 61 1
= 55110 1
imp 55111 92
all 55112
imp 55113 92
imp 55114 92
imp 259 55115
imp 55116 92
spec 55106 1 5550
* 217 1
+ 55119 1
= 55120 1
spec 55112 1 5550
* 9 1
+ 55123 1
= 55124 0
mul0 217
law 55126
add0 55119
law 55128
subst 55125 55119 1 55127 55129
mp 55121 55122 55130
intro 55131
mp 55114 51682 55132
intro 55133
mp 55117 55118 55134
intro 55135
mp 55108 55109 55136
+ 742 8
= 55138 261
imp 55139 92
all 55140
imp 55141 92
imp 55142 92
imp 12103 55143
imp 55144 92
imp 55145 92
all 55146
imp 55147 92
mp 271 5550 5550
intro 55149
intro 55150
mp 273 5550 55151
intro 55152
dne 55153
+ 12220 8
= 55155 447
imp 55156 92
all 55157
imp 55158 92
imp 55159 92
imp 49521 55160
imp 55161 92
imp 55162 92
all 55163
imp 55164 92
= 9 261
imp 55166 92
= 38773 447
imp 55168 92
all 55169
imp 55170 92
+ 742 192
= 55172 261
imp 55173 92
all 55174
imp 55175 92
imp 55176 92
imp 55171 55177
imp 55178 92
spec 55163 9 5550
imp 16217 92
imp 55181 38836
imp 5544 55182
spec 234 9 5550
spec 55183 261 55184
mp 46654 55185 5550
mp 55167 55186 5550
mp 55171 5550 55187
+ 266 9
= 55189 192
spec 55174 0 5550
+ 739 192
= 55192 0
s 267
s 47340
= 55195 217
refl 55194
law 55197
subst 55196 267 20 5550 55198
addS 266 8
law 55200
subst 55193 55194 192 55199 55201
mp 55190 55191 55202
intro 55203
mp 55176 55188 55204
intro 55205
mp 55179 55180 55206
intro 55207
mp 55165 5550 55208
intro 55209
+ 742 1
= 55211 261
imp 55212 92
all 55213
imp 55214 92
imp 55215 92
imp 23454 55216
imp 55217 92
spec 55163 1 5550
mp 23454 5550 23742
* 261 217
+ 55221 1
= 55222 192
spec 55213 217 5550
+ 52929 1
= 55225 0
+ 266 261
= 52774 0
+ 67 0
+ 67 192
= 55229 55230
subst 51747 9 261 5550 53394
subst 5279 261 9 55232 22115
+ 61 9
refl 55234
law 55235
subst 55231 9 261 55233 55236
subst 55228 55189 192 55202 55237
mulS 261 0
law 55239
add0 55221
law 55241
subst 55226 55221 55227 55240 55242
subst 55226 55227 192 55238 55243
mp 55223 55224 55244
intro 55245
mp 55215 55220 55246
intro 55247
mp 55218 55219 55248
intro 55249
mp 55165 5550 55250
intro 55251
mp 55167 55210 55252
intro 55253
dne 55254
mp 55165 5550 55255
intro 55256
gen 55257
mp 270 55154 55258
intro 55259
dne 55260
intro 55261
mp 273 5550 47475
intro 55263
dne 55264
mp 265 55262 55265
mp 55148 5550 55266
intro 55267
gen 55268
mp 276 5550 55269
intro 55270
dne 55271
intro 55272
gen 55273
mp 55098 55137 55274
gen 55275
mp 279 55086 55276
intro 55277
gen 53131
mp 260 55278 55279
intro 55280
= 245 244
= 244 17699
imp 55283 12421
imp 2486 55284
= 17699 245
imp 55286 774
imp 4911 55287
all 55288
spec 250 8 5550
spec 55289 20 55290
spec 55285 0 55291
mp 935 55292 33415
* 136 9
= 0 55294
refl 244
law 55296
subst 55295 244 245 5550 55297
mp 55282 55293 55298
subst 580 8 20 55299 11713
mp 40 5550 55300
intro 55301
= 17699 244
imp 55303 11815
imp 156 55304
= 12763 245
imp 55306 52325
imp 4905 55307
all 55308
spec 250 20 5550
spec 55309 8 55310
spec 55305 0 55311
mp 141 55312 5550
mp 246 55313 5550
mp 40 5550 55314
intro 55315
mp 33401 55302 55316
intro 55317
dne 55318
intro 55319
gen 55320
gen 55321
gen 55322
mp 254 55281 55323
intro 55324
= 51331 1
= 151 152
= 0 11159
refl 12265
law 55329
subst 55328 12265 136 12269 55330
subst 55327 1 0 16786 55331
subst 10324 137 20 5550 55332
intro 55333
= 55229 1
= 32119 1
imp 55336 215
spec 242 67 5550
spec 55337 0 55338
+ 12792 8
= 55340 0
mulS 0 8
law 55342
refl 51331
law 55344
subst 4219 51331 55229 55343 55345
subst 55341 51331 1 5550 55346
mp 55335 55339 55347
mp 215 55334 55348
intro 55349
+ 55294 51331
+ 55294 1
= 55351 55352
+ 0 4218
= 55354 2
= 4218 1
imp 55355 55356
+ 0 5286
= 55358 16
= 5286 8
imp 55359 55360
all 55361
spec 49 51331 5550
spec 55362 1 55363
spec 55357 55294 55364
+ 28162 4218
= 55366 0
* 137 9
* 16292 192
= 55369 0
* 20 9
* 136 192
= 55372 0
+ 28162 1
= 0 55374
add0 55294
law 55376
refl 55352
law 55378
subst 55375 55352 55294 55377 55379
= 0 28162
refl 55294
law 55382
subst 55381 55294 55371 5550 55383
subst 55373 55294 55352 55380 55384
= 55369 3093
refl 55368
law 55387
subst 55386 137 20 5550 55388
subst 55370 55371 55352 55385 55389
+ 3362 136
+ 67 55391
+ 0 55392
= 0 55369
* 19262 12310
* 34675 16196
= 55396 0
+ 0 67
+ 55398 55391
+ 50436 0
+ 8 32119
= 55400 55401
spec 25 67 22040
spec 55402 55391 55403
* 0 12310
* 136 12310
+ 55405 55406
* 8 16196
+ 55408 28169
= 55409 0
+ 55398 55406
+ 50436 28169
= 55412 55400
= 28169 0
+ 136 3362
spec 12260 3362 12261
+ 12236 172
= 28174 0
+ 136 172
= 28178 152
refl 55419
law 55421
subst 55420 172 3362 12695 55422
= 28174 50701
refl 55417
law 55425
subst 55424 12236 136 30504 55426
subst 55418 55419 55415 55423 55427
spec 30516 8 30522
subst 55414 55417 55415 55428 55429
subst 55414 55415 55391 55416 55430
refl 55411
law 55432
subst 55413 55406 55391 55431 55433
+ 0 28169
= 55409 55435
= 55408 0
+ 55 67
+ 3394 12792
+ 0 12792
= 55439 55440
refl 55438
law 55442
subst 55441 55 0 10692 55443
spec 10699 8 10700
subst 55437 55438 55398 55444 55445
refl 55407
law 55447
subst 55436 55405 55398 55446 55448
subst 55410 55411 55399 55434 55449
spec 34703 12310 34705
subst 55397 55407 55399 55450 55451
subst 55397 55399 55393 55404 55452
* 19262 9
* 34675 192
= 55455 34701
refl 55454
law 55457
subst 55456 9 12310 16240 55458
subst 55386 137 19262 34763 55388
subst 55370 55454 55395 55459 55460
subst 55370 55395 55393 55453 55461
subst 55394 55368 55393 55462 55388
+ 55391 55398
+ 28165 50436
= 55465 0
+ 67 136
+ 0 55467
+ 3362 55468
+ 12792 151
+ 8 55470
+ 4721 55471
= 55472 0
+ 3362 55467
+ 0 55474
+ 4721 55470
+ 8 55476
= 55477 11
+ 4721 32119
+ 12792 34881
= 55479 55480
spec 50598 67 50599
spec 55481 136 55482
refl 55475
law 55484
subst 55478 55474 55392 55483 55485
spec 50598 0 50599
spec 49778 55467 55487
subst 55473 55475 55393 55486 55488
+ 136 55398
+ 3362 55490
+ 151 50436
+ 4721 55492
= 55493 34881
= 55492 0
+ 136 67
+ 0 55496
+ 151 12792
+ 8 55498
= 55499 11
spec 12260 67 12261
refl 55497
law 55502
subst 55500 55496 55467 55501 55503
spec 16327 67 48414
subst 55495 55497 55468 55504 55505
refl 55491
law 55507
subst 55494 55490 55468 55506 55508
+ 28165 0
+ 4721 152
= 55510 55511
+ 1315 8
+ 55513 0
= 55514 50594
all 55515
spec 26 3362 5550
spec 55516 136 55517
spec 55512 55398 55518
subst 55466 55491 55469 55509 55519
subst 55466 55469 55393 55489 55520
+ 55391 51331
+ 28165 4218
= 55523 55510
= 4218 0
= 4218 62
subst 55526 9 12310 16240 55345
subst 55525 55405 55398 55446 55527
refl 55522
law 55529
subst 55524 51331 55398 55528 55530
= 55366 55354
= 28162 0
= 28162 4568
subst 55534 9 12310 16240 55383
subst 55533 55406 55391 55431 55535
refl 55351
law 55537
subst 55532 55294 55391 55536 55538
subst 55367 55522 55464 55531 55539
subst 55367 55464 55393 55521 55540
subst 55367 55393 55368 55463 55541
subst 55367 55368 55352 55390 55542
mp 55353 55365 55543
mp 55326 55350 55544
mp 11815 5550 55545
intro 55546
gen 55547
mp 140 5550 55548
intro 55549
dne 55550
intro 55551
intro 55552
gen 55553
gen 55554
gen 55555
mp 251 55325 55556
intro 55557
+ 8 217
= 55559 1
= 217 1
imp 55560 55561
imp 241 55562
all 55563
= 2 1
imp 55565 1594
ind 241
mp 55566 55567 37095
= 12 1
nz 11
law 55570
= 20412 0
+ 20 9
= 0 55573
addS 8 0
law 55575
refl 55559
law 55577
subst 55574 55559 12 55576 55578
subst 55572 55559 1 5550 55579
mp 55569 55571 55580
intro 55581
dne 55582
intro 55583
intro 55584
gen 55585
mp 55564 55568 55586
gen 55587
mp 243 55558 55588
intro 55589
spec 44401 0 44402
mp 132 55591 5550
mp 211 55592 5550
mp 210 44808 55593
mp 228 55594 5550
mp 39342 44782 55595
intro 55596
dne 55597
intro 55598
intro 55599
gen 55600
gen 55601
mp 239 55590 55602
intro 55603
spec 450 0 5550
= 38882 0
= 0 157
refl 159
law 55608
subst 55607 159 20 5550 55609
subst 668 20 159 55610 10336
= 38882 152
+ 136 217
+ 151 9
= 0 55614
= 55614 0
+ 151 12310
= 55617 0
+ 54 16292
= 55619 255
refl 16323
law 55621
subst 55620 137 19262 34763 55622
spec 16207 0 16213
subst 55618 16323 34673 55623 55624
= 55614 152
refl 55613
law 55627
subst 55626 217 255 22008 55628
subst 55616 16322 34673 55625 55629
subst 55615 55613 34673 55630 55628
+ 11128 8
= 55632 0
spec 22571 0 22572
subst 55633 16323 34673 55623 55634
= 38882 16
refl 545
law 55637
subst 55636 261 12230 12279 55638
subst 55606 24167 34673 55635 55639
subst 55606 34673 55613 55631 55640
subst 55612 217 8 50889 55641
subst 55606 159 20 55611 55642
mp 2448 55605 55643
intro 55644
mp 452 5550 55645
intro 55646
gen 55647
mp 220 38431 55648
intro 55649
dne 55650
mp 2451 5550 55651
intro 55652
= 136 137
subst 55654 1 0 16786 44952
subst 12426 28 8 5550 55655
mp 40 5550 55656
intro 55657
dne 55658
mp 2451 5550 55659
intro 55660
mp 216 55653 55661
intro 55662
dne 55663
mp 2451 5550 55664
intro 55665
gen 55666
mp 131 5550 55667
intro 55668
dne 55669
intro 55670
intro 55671
gen 55672
gen 55673
mp 235 55604 55674
intro 55675
imp 355 38782
all 55677
imp 230 55678
all 55679
imp 115 92
imp 55681 4473
all 55682
ind 230
mp 115 5550 16852
intro 55685
dne 55686
intro 55687
gen 55688
mp 55683 55684 55689
spec 199 0 5550
spec 198 20 55691
spec 33412 0 5550
imp 1154 21266
spec 199 20 5550
spec 55694 0 55695
mp 145 55696 5550
subst 7568 217 8 50889 55697
mp 2451 5550 55698
intro 55699
mp 891 55693 55700
mp 887 55692 55701
subst 5297 217 8 50889 55702
mp 17819 5550 55703
intro 55704
gen 55705
mp 220 38431 55706
intro 55707
dne 55708
mp 38782 5550 55709
intro 55710
spec 115 9 5550
subst 11409 1 0 16786 55712
mp 38782 5550 55713
intro 55714
mp 216 55711 55715
intro 55716
dne 55717
intro 55718
gen 55719
intro 55720
gen 55721
mp 55680 55690 55722
mp 231 55676 55723
intro 55724
imp 55561 92
= 9 217
imp 55727 92
all 55728
imp 55729 92
imp 55726 55730
imp 222 55731
all 55732
imp 1594 92
= 1 217
imp 55735 92
all 55736
imp 55737 92
imp 55734 55738
ind 222
mp 1594 5550 14056
intro 55741
dne 55742
intro 55743
mp 55739 55740 55744
= 217 217
spec 55728 0 5550
refl 217
law 55748
mp 55746 55747 55749
intro 55750
intro 55751
intro 55752
gen 55753
mp 55733 55745 55754
mp 223 55725 55755
intro 55756
spec 133 8 12129
subst 580 8 0 5550 11713
mp 425 55758 55759
mp 228 44809 55760
mp 39342 44782 55761
intro 55762
intro 55763
gen 55764
gen 55765
mp 214 55757 55766
intro 55767
nz 0
law 55769
= 55559 16225
= 22012 2
= 9 1
imp 55772 55773
+ 0 192
= 55775 16
= 192 8
imp 55776 55777
all 55778
spec 49 217 5550
spec 55779 1 55780
spec 55774 8 55781
= 55573 0
= 0 15958
refl 16225
law 55785
subst 55784 16225 8 16230 55786
subst 50207 8 16225 55787 5550
+ 20 12310
= 55789 0
spec 16145 0 16151
subst 55790 21972 50204 50214 55791
= 55573 28
subst 55793 217 255 22008 55578
subst 55783 21971 50204 55792 55794
subst 55783 50204 10 50225 55795
subst 55783 10 16225 55788 55796
mp 55771 55782 55797
mp 55561 55770 55798
mp 92 5550 55799
intro 55800
gen 55801
mp 203 5550 55802
intro 55803
dne 55804
intro 55805
gen 55806
mp 206 55768 55807
intro 55808
spec 52528 0 5550
+ 261 8
= 55811 217
= 0 159
refl 28
law 55814
subst 55813 28 8 5550 55815
subst 580 8 28 55816 11713
= 55811 0
+ 54 45
s 28
= 0 16131
= 16131 0
+ 45 54
= 16138 0
+ 0 16196
spec 21973 20 21975
+ 0 16222
= 16153 11
refl 55827
law 55829
subst 55828 16222 16196 24081 55830
+ 16134 0
= 55832 16147
spec 25 20 22040
spec 55833 54 55834
subst 55824 55827 55825 55831 55835
subst 55824 55825 55819 55826 55836
s 45
= 0 16138
+ 45 1
s 55840
= 16172 217
add0 45
law 55843
refl 55841
law 55845
subst 55842 55840 45 55844 55846
addS 45 1
law 55848
subst 55824 55841 55838 55847 55849
refl 55823
law 55851
subst 55839 55823 55838 55850 55852
= 16131 217
refl 55820
law 55855
subst 55854 28 45 19265 55856
subst 55822 55838 55823 55853 55857
subst 55822 55823 55819 55837 55858
subst 55821 55820 55819 55859 55856
+ 12230 8
= 55861 0
= 16199 255
refl 16144
law 55864
subst 55863 28 45 19265 55865
spec 24168 0 24169
subst 55862 16144 55819 55866 55867
= 55811 16
refl 193
law 55870
subst 55869 192 16196 24233 55871
subst 55818 50215 55819 55868 55872
subst 55818 55819 55820 55860 55873
subst 55812 28 8 55817 55874
mp 194 55810 55875
intro 55876
mp 52530 5550 55877
intro 55878
gen 55879
mp 131 5550 55880
intro 55881
dne 55882
intro 55883
gen 55884
gen 55885
mp 200 55809 55886
intro 55887
spec 154 0 5550
+ 137 8
= 55890 21
= 16340 137
= 16292 136
imp 55892 55893
= 30289 11
imp 55895 14773
all 55896
spec 43 137 5550
spec 55897 20 55898
spec 55894 8 55899
+ 16292 20
= 55901 0
+ 0 16134
+ 157 8
= 0 55904
= 55904 0
+ 16139 8
= 55907 0
+ 8 19262
spec 35 136 48272
+ 20 16292
= 55911 28
refl 16147
law 55913
subst 55912 137 19262 34763 55914
spec 16161 0 16165
subst 55908 16147 55909 55915 55916
subst 55908 55909 55903 55910 55917
= 55904 16
refl 183
law 55920
subst 55919 159 16134 16188 55921
subst 55906 55832 55903 55918 55922
subst 55905 183 55903 55923 55921
+ 19262 8
+ 34675 20
= 55926 0
+ 0 159
+ 8 157
= 55929 11
refl 55928
law 55931
subst 55930 159 16134 16188 55932
spec 34739 8 34740
subst 55927 55928 55903 55933 55934
= 55901 45
refl 55890
law 55937
subst 55936 137 19262 34763 55938
subst 55902 55925 55903 55935 55939
subst 55902 55903 183 55924 55940
subst 55902 183 21 5550 55941
mp 55891 55900 55942
mp 138 55889 55943
intro 55944
mp 156 5550 55945
intro 55946
gen 55947
mp 186 5550 55948
intro 55949
dne 55950
intro 55951
gen 55952
gen 55953
gen 55954
mp 191 55888 55955
intro 55956
= 54581 170
imp 55958 92
all 55959
imp 55960 92
= 54593 1555
imp 55962 92
all 55963
imp 55964 92
+ 3362 4568
+ 1555 55966
= 55967 170
spec 55963 55966 5550
+ 4721 67
+ 3629 55970
= 55971 1475
= 0 20353
refl 1023
law 55974
subst 55973 1023 151 5550 55975
subst 4895 151 1023 55976 8560
* 20353 8
+ 4721 55978
+ 3629 55979
* 20353 0
= 55980 55981
subst 34637 137 20 5550 34651
subst 668 20 137 55983 10336
= 55980 0
+ 3362 1315
+ 10622 55986
+ 67 55987
* 1023 137
* 20353 16292
= 0 55990
= 55990 0
+ 8 733
* 55993 19262
+ 20 1056
* 55995 34675
= 55996 0
+ 67 3362
+ 10622 1315
+ 55998 55999
+ 12792 4721
+ 1355 17428
+ 56001 56002
= 56003 0
+ 3362 55999
+ 67 56005
+ 4721 56002
+ 12792 56007
= 56008 32119
+ 4721 47950
+ 1355 34881
= 56010 56011
spec 50598 10622 50599
spec 56012 1315 56013
refl 56006
law 56015
subst 56009 56005 55987 56014 56016
+ 56001 0
= 56018 55480
spec 42521 3362 42522
spec 56019 55999 56020
subst 56004 56006 55988 56017 56021
* 8 19262
* 733 19262
+ 56023 56024
* 20 34675
* 1056 34675
+ 56026 56027
= 56028 0
+ 55998 56024
+ 56001 56027
= 56031 56018
= 56027 0
+ 4536 1555
+ 17573 3629
= 56035 0
+ 10622 1555
+ 1355 3629
= 56038 47950
refl 56037
law 56040
subst 56039 1555 1315 41436 56041
+ 0 3629
= 56035 56043
refl 56034
law 56045
subst 56044 4536 10622 41480 56046
subst 56036 56037 55999 56042 56047
spec 19997 0 19998
spec 28196 136 56049
subst 56033 56034 55999 56048 56050
refl 56030
law 56052
subst 56032 56024 55999 56051 56053
+ 0 56027
= 56028 56055
= 56026 0
+ 62 3362
+ 72 4721
= 56059 34902
refl 56058
law 56061
subst 56060 62 67 13527 56062
spec 75 136 42056
subst 56057 56058 55998 56063 56064
refl 56025
law 56066
subst 56056 56023 55998 56065 56067
subst 56029 56030 56000 56054 56068
* 55995 0
+ 73 7703
= 56070 56071
spec 34926 733 34927
spec 56072 19262 56073
subst 55997 56025 56000 56069 56074
subst 55997 56000 55988 56022 56075
* 55993 137
* 55995 16292
= 56078 56070
refl 56077
law 56080
subst 56079 137 19262 34763 56081
* 0 16292
= 55990 56083
spec 19334 8 19335
refl 55989
law 56086
subst 56084 1023 55993 56085 56087
subst 55992 56077 55994 56082 56088
subst 55992 55994 55988 56076 56089
subst 55991 55989 55988 56090 56087
+ 10622 3362
+ 67 56092
+ 1315 56093
+ 1355 4721
+ 12792 56095
+ 17428 56096
= 56097 0
+ 1315 56092
+ 67 56099
+ 17428 56095
+ 12792 56101
= 56102 32119
= 56101 0
+ 1315 3362
+ 10622 56105
+ 17428 4721
+ 1355 56107
= 56108 47950
+ 17428 0
+ 0 17428
= 56110 56111
spec 18 1315 5550
spec 56112 3362 56113
refl 56106
law 56115
subst 56109 56105 55986 56114 56116
+ 17428 47950
+ 1355 56110
= 56118 56119
+ 17524 11
+ 17524 0
+ 8 56122
= 56121 56123
all 56124
spec 37 1315 5550
spec 56125 10622 56126
spec 56120 3362 56127
subst 56104 56106 55987 56117 56128
refl 56100
law 56130
subst 56103 56099 55987 56129 56131
+ 17428 32119
+ 12792 56110
= 56133 56134
spec 56125 67 56126
spec 56135 56092 56136
subst 56098 56100 55988 56132 56137
* 1023 0
+ 3362 56139
+ 1315 56140
+ 17428 55979
= 56142 56110
= 55979 0
+ 67 10622
+ 3362 56145
+ 12792 1355
+ 4721 56147
= 56148 0
+ 3362 10622
+ 67 56150
+ 4721 1355
+ 12792 56152
= 56153 32119
spec 50458 10622 50459
refl 56151
law 56156
subst 56154 56150 56092 56155 56157
spec 55481 10622 55482
subst 56149 56151 56093 56158 56159
= 55979 34881
= 55978 0
* 55993 0
* 55995 8
= 56164 0
+ 62 4536
+ 72 17573
= 56167 0
+ 67 4536
+ 12792 17573
= 56170 32119
refl 56169
law 56172
subst 56171 4536 10622 41480 56173
= 56167 19966
refl 56166
law 56176
subst 56175 62 67 13527 56177
subst 56168 56169 56145 56174 56178
spec 56072 0 56073
subst 56165 56166 56145 56179 56180
= 55978 67
refl 56139
law 56183
subst 56182 1023 55993 56085 56184
subst 56162 56163 56145 56181 56185
refl 56140
law 56187
subst 56161 56139 56145 56186 56188
subst 56144 56146 56093 56160 56189
refl 56141
law 56191
subst 56143 56140 56093 56190 56192
+ 0 55979
= 55980 56194
+ 1555 56140
refl 56196
law 56197
subst 56195 1555 1315 41436 56198
subst 55985 56141 56094 56193 56199
subst 55985 56094 55988 56138 56200
subst 55985 55988 55989 56091 56201
subst 55982 137 20 55984 56202
subst 55972 1023 151 55977 56203
mp 55968 55969 56204
intro 56205
mp 55965 5550 56206
intro 56207
gen 56208
mp 140 5550 56209
intro 56210
dne 56211
mp 55961 5550 56212
intro 56213
gen 56214
mp 155 5550 56215
intro 56216
dne 56217
intro 56218
intro 56219
gen 56220
gen 56221
gen 56222
gen 56223
mp 182 55957 56224
intro 56225
+ 1818 0
= 56227 157
imp 56228 92
all 56229
imp 56230 92
+ 1558 0
= 56232 1818
imp 56233 92
all 56234
imp 56235 92
+ 1818 11
= 56237 157
spec 56234 11 5550
+ 1558 21
= 56240 19262
+ 20353 0
= 56240 56242
= 56240 0
+ 8 16259
+ 0 56245
+ 1023 137
+ 20353 16292
= 0 56248
= 56248 0
+ 55993 19262
+ 55995 34675
= 56252 0
+ 0 16259
+ 8 56254
spec 35 16259 48272
+ 733 19262
+ 8 56257
+ 1056 34675
+ 20 56259
= 56260 28
= 56259 0
+ 0 1818
+ 8 1558
= 56264 11
spec 19334 136 19335
refl 56263
law 56267
subst 56265 1818 16259 56266 56268
spec 40261 0 40262
spec 10715 136 56270
subst 56262 56263 56254 56269 56271
refl 56258
law 56273
subst 56261 56257 56254 56272 56274
+ 55995 0
+ 20 1889
= 56276 56277
spec 16163 733 16164
spec 56278 19262 56279
subst 56253 56258 56255 56275 56280
subst 56253 56255 56246 56256 56281
+ 55993 137
+ 55995 16292
= 56284 56276
refl 56283
law 56286
subst 56285 137 19262 34763 56287
+ 0 16292
= 56248 56289
refl 56247
law 56291
subst 56290 1023 55993 56085 56292
subst 56250 56283 56251 56288 56293
subst 56250 56251 56246 56282 56294
subst 56249 56247 56246 56295 56292
+ 16259 16
+ 151 1056
+ 56298 19671
= 56299 0
+ 0 55993
+ 136 56301
+ 8 55995
+ 151 56303
= 56304 0
+ 136 55993
+ 0 56306
+ 151 55995
+ 8 56308
= 56309 11
+ 151 28
= 56311 16160
spec 16211 8 16212
spec 56312 733 56313
refl 56307
law 56315
subst 56310 56306 56245 56314 56316
spec 16327 55993 48414
subst 56305 56307 56246 56317 56318
+ 733 16
+ 136 56320
+ 1056 19671
+ 151 56322
= 56323 152
= 56322 0
+ 0 1023
+ 8 20353
= 56327 11
refl 56326
law 56329
subst 56328 1023 55993 56085 56330
spec 10715 8 56270
subst 56325 56326 56301 56331 56332
refl 56321
law 56334
subst 56324 56320 56301 56333 56335
+ 56298 0
+ 151 1889
= 56337 56338
spec 22530 733 22531
spec 56339 16 56340
subst 56300 56321 56302 56336 56341
subst 56300 56302 56246 56319 56342
+ 16259 11
+ 56298 21
= 56345 56337
refl 56344
law 56347
subst 56346 11 16 19693 56348
+ 0 21
= 56240 56350
refl 56237
law 56352
subst 56351 1818 16259 56266 56353
subst 56244 56344 56297 56349 56354
subst 56244 56297 56246 56343 56355
subst 56244 56246 56247 56296 56356
subst 56243 137 20 55984 56357
subst 56241 1023 151 55977 56358
mp 56238 56239 56359
intro 56360
mp 56236 5550 56361
intro 56362
gen 56363
mp 140 5550 56364
intro 56365
dne 56366
mp 56231 5550 56367
intro 56368
gen 56369
mp 155 5550 56370
intro 56371
dne 56372
intro 56373
intro 56374
gen 56375
gen 56376
gen 56377
gen 56378
mp 169 56226 56379
intro 56380
= 16325 20
spec 30286 11 5550
+ 733 21
= 56384 0
= 56384 16
= 0 4269
subst 56387 16292 136 5550 46325
subst 9606 136 16292 56388 14108
+ 0 34675
+ 4269 8
= 0 56391
= 56391 0
+ 46483 8
= 56394 0
+ 8 12259
spec 35 151 48272
+ 20 1023
= 56398 28
spec 11153 0 11154
refl 16326
law 56401
subst 56399 152 12259 56400 56402
+ 46483 0
+ 20 2916
= 56404 56405
spec 16163 151 16164
spec 56406 0 56407
subst 56395 16326 56396 56403 56408
subst 56395 56396 56390 56397 56409
= 56391 16
spec 11153 8 11154
refl 16340
law 56413
subst 56411 16292 34675 56412 56414
subst 56393 34738 56390 56410 56415
subst 56392 16340 56390 56416 56414
+ 151 16
+ 733 19671
= 56419 0
+ 8 4269
= 56421 11
refl 56289
law 56423
subst 56422 16292 34675 56412 56424
spec 10716 0 10717
spec 16210 8 56426
subst 56420 56289 56390 56425 56427
= 56384 2916
refl 16325
law 56430
subst 56429 11 16 19693 56431
subst 56385 56418 56390 56428 56432
subst 56385 56390 16340 56417 56433
subst 56386 16292 136 56389 56434
subst 56385 137 20 55984 56435
mp 56382 56383 56436
intro 56437
mp 30288 5550 56438
intro 56439
gen 56440
mp 140 5550 56441
intro 56442
dne 56443
mp 4911 5550 56444
intro 56445
gen 56446
mp 140 5550 56447
intro 56448
dne 56449
intro 56450
intro 56451
gen 56452
gen 56453
gen 56454
mp 150 56381 56455
intro 56456
spec 130 1 5550
= 15958 0
subst 56459 8 0 5550 16230
mp 37088 56458 56460
intro 56461
intro 56462
gen 56463
gen 56464
mp 135 56457 56465
intro 56466
= 21867 217
spec 124 54 5550
= 0 9
subst 56470 217 255 22008 55749
subst 21994 255 217 56471 21992
mp 56468 56469 56472
intro 56473
gen 56474
mp 127 56467 56475
intro 56476
spec 118 0 5550
mp 30243 56478 30249
intro 56479
gen 56480
gen 56481
mp 122 56477 56482
intro 56483
spec 113 0 5550
mp 6 56485 52260
intro 56486
gen 56487
mp 116 56484 56488
intro 56489
spec 108 1 5550
mp 3 56491 21998
intro 56492
gen 56493
mp 111 56490 56494
intro 56495
= 13522 1
spec 103 1 5550
mul0 0
law 56499
mp 56497 56498 56500
intro 56501
gen 56502
mp 106 56496 56503
intro 56504
spec 98 0 5550
mp 59 56506 16306
intro 56507
gen 56508
mp 101 56505 56509
intro 56510
spec 93 54 5550
mp 56 56512 10692
intro 56513
gen 56514
mp 96 56511 56515
intro 56516
* 20 245
= 12762 56518
imp 87 56519
all 56520
* 8 13522
= 1720 56522
ind 87
= 14113 73
= 0 16906
refl 13522
law 56527
subst 56526 13522 1 56500 56528
refl 16906
law 56530
subst 56525 1 13522 56529 56531
= 0 14113
subst 56533 16906 1 16908 56531
subst 12581 16906 56522 56532 56534
mul0 62
law 56536
subst 13518 1 56522 56535 56537
mp 56523 56524 56538
* 640 9
= 56540 0
+ 85 72
* 640 8
+ 56543 640
= 56544 0
+ 86 72
+ 50834 640
= 56547 0
+ 62 8
* 20 56549
+ 72 20
* 136 56551
= 56552 670
= 0 55371
mulS 8 0
law 56555
refl 245
law 56557
subst 56554 245 56549 56556 56558
refl 56550
law 56560
subst 56553 56549 245 56559 56561
= 0 56552
* 136 616
+ 50834 670
= 56564 56565
spec 12251 62 12252
spec 56566 8 56567
subst 56563 56550 56546 56568 56561
subst 56548 56550 56518 56562 56569
= 56544 50057
refl 56542
law 56572
subst 56571 85 86 5550 56573
subst 56545 56546 56518 56570 56574
mulS 72 0
law 56576
subst 56541 56542 56518 56575 56577
intro 56578
gen 56579
mp 56521 56539 56580
gen 56581
gen 56582
mp 90 56517 56583
intro 56584
* 4364 8
= 56586 0
* 0 21
* 8 4364
= 56589 0
+ 13524 67
+ 3362 12792
= 56592 0
+ 73 67
+ 172 12792
= 56595 18217
spec 69 0 5550
spec 68 8 56597
refl 56594
law 56599
subst 56596 67 62 56598 56600
= 56592 55440
spec 68 20 56597
refl 56591
law 56604
subst 56602 13524 73 56603 56605
subst 56593 56594 80 56601 56606
spec 16389 8 16390
subst 56590 56591 80 56607 56608
* 4364 0
* 0 4364
= 56610 56611
spec 69 21 5550
spec 56612 0 56613
subst 56587 56588 80 56609 56614
gen 56615
gen 56616
gen 56617
mp 84 56585 56618
intro 56619
* 20 55559
+ 72 244
= 56621 56622
imp 75 56623
all 56624
* 8 2
+ 62 16906
= 56626 56627
ind 75
* 20 16225
= 56630 0
+ 62 1
+ 72 1
= 56633 616
refl 56632
law 56635
subst 56634 1 16906 56534 56636
= 0 56633
add0 62
law 56639
subst 56638 56632 62 56640 56636
subst 16905 56632 56627 56637 56641
= 56630 73
refl 56626
law 56644
subst 56643 2 0 21998 56645
subst 56631 62 56627 56642 56646
mp 56628 56629 56647
* 136 55573
= 56649 0
* 20 12
* 136 20412
= 56652 0
+ 71 20
* 136 21
+ 56655 136
= 56656 0
+ 74 20
+ 640 172
+ 56659 136
= 56660 0
+ 73 20
+ 72 56662
+ 172 136
+ 640 56664
= 56665 641
mulS 20 0
law 56667
subst 55295 244 56662 56668 55297
refl 56663
law 56670
subst 56666 56662 244 56669 56671
+ 56659 0
+ 640 18217
= 56673 56674
+ 52311 0
+ 758 11
= 56676 56677
all 56678
spec 26 72 5550
spec 56679 73 56680
spec 56675 20 56681
subst 56661 56663 56622 56672 56682
= 56656 19262
refl 56654
law 56685
subst 56684 71 74 5550 56686
subst 56657 56658 56622 56683 56687
mulS 20 11
law 56689
subst 56653 56654 56622 56688 56690
= 56649 670
refl 56621
law 56693
subst 56692 55559 12 55576 56694
subst 56650 56651 56622 56691 56695
intro 56696
gen 56697
mp 56625 56648 56698
gen 56699
gen 56700
mp 78 56620 56701
intro 56702
= 245 55002
imp 68 56704
all 56705
= 13522 51
ind 68
= 16906 0
subst 56709 1 51 35036 56500
mp 56707 56708 56710
= 55371 0
= 56551 0
+ 67 8
= 0 44411
spec 65 0 5550
spec 64 8 56716
refl 55002
law 56718
subst 56715 55002 56714 56717 56719
= 56551 45
refl 56549
law 56722
subst 56721 62 67 5550 56723
subst 56713 56714 55002 56720 56724
subst 56712 56549 55002 56725 56556
intro 56726
gen 56727
mp 56706 56711 56728
gen 56729
mp 70 56703 56730
intro 56731
* 9 217
+ 245 217
= 56733 56734
imp 64 56735
all 56736
+ 13522 1
= 55119 56738
ind 64
= 55123 0
+ 16906 1
= 0 56742
add0 13522
law 56744
refl 56738
law 56746
subst 56743 56738 13522 56745 56747
subst 12581 13522 56738 56748 56529
subst 56741 1 56738 56749 55127
mp 56739 56740 56750
* 192 9
= 56752 0
+ 1603 192
= 56754 0
+ 63 9
+ 72 8
+ 56757 192
= 56758 0
+ 63 8
s 56760
+ 56757 20
s 56762
= 56763 0
+ 56549 0
s 56765
+ 56551 8
s 56767
= 56768 0
+ 56549 217
+ 56551 9
= 56771 22012
refl 56770
law 56773
subst 56772 56549 245 56559 56774
= 0 56771
addS 56549 0
law 56777
subst 56776 56770 56766 56778 56774
subst 56769 56770 56734 56775 56779
= 56763 217
+ 56757 0
+ 616 8
= 56782 56783
+ 993 0
+ 641 8
= 56785 56786
all 56787
spec 32 62 5550
spec 56788 0 56789
spec 56784 8 56790
refl 56761
law 56792
subst 56781 56760 56765 56791 56793
subst 56764 56766 56734 56780 56794
addS 63 8
law 56796
subst 56759 56761 56734 56795 56797
= 56754 55775
subst 56799 61 63 5550 55236
subst 56755 56756 56734 56798 56800
mulS 9 0
law 56802
subst 56753 55234 56734 56801 56803
intro 56804
gen 56805
mp 56737 56751 56806
gen 56807
mp 66 56732 56808
intro 56809
* 54 217
= 56811 217
imp 59 56812
all 56813
* 54 1
= 56815 1
ind 59
mul0 54
law 56818
mp 56816 56817 56819
* 54 9
= 56821 0
+ 58 54
+ 809 54
= 56824 0
+ 58 1
s 56826
+ 809 1
s 56828
= 56829 0
subst 54381 58 0 5550 54383
= 56829 217
add0 58
law 56833
refl 56827
law 56835
subst 56832 56826 58 56834 56836
subst 56830 54374 217 56831 56837
addS 58 1
law 56839
subst 56825 56827 217 56838 56840
mulS 54 0
law 56842
subst 56822 56823 217 56841 56843
intro 56844
gen 56845
mp 56814 56820 56846
mp 60 56810 56847
intro 56848
= 3394 0
+ 13522 0
+ 16906 8
= 56852 0
= 56852 16
refl 56851
law 56855
subst 56854 13522 1 56500 56856
subst 56853 5 0 52260 56857
mulS 0 1
law 56859
subst 56850 56851 0 56858 56860
gen 56861
mp 57 56849 56862
intro 56863
* 1 217
= 56865 1
imp 52 56866
all 56867
= 334 1
ind 52
mp 56869 56870 54962
* 1 9
= 56872 0
+ 51 1
+ 35011 1
= 56875 0
add0 51
law 56877
subst 56876 51 1 5550 56878
mulS 1 0
law 56880
subst 56873 56874 1 56879 56881
intro 56882
gen 56883
mp 56868 56871 56884
mp 53 56864 56885
intro 56886
= 137 28
imp 56888 11815
= 152 11
imp 56890 52325
all 56891
spec 43 20 5550
spec 56892 8 56893
spec 56889 0 56894
= 159 0
= 16134 0
subst 56897 16 11 33417 5550
subst 56896 45 11 56898 19265
mp 39 56895 56899
intro 56900
gen 56901
gen 56902
gen 56903
mp 50 56887 56904
intro 56905
+ 20 217
= 56907 55559
imp 56908 40
imp 41 56909
all 56910
= 16225 2
imp 56912 128
ind 41
subst 56459 2 0 21998 5550
subst 775 16225 0 56915 55787
intro 56916
mp 56913 56914 56917
= 55820 12
inj 28 11
law 56920
= 16130 0
subst 56922 55559 12 55576 5550
= 0 16130
addS 20 0
law 56925
refl 56907
law 56927
subst 56924 56907 55820 56926 56928
subst 55822 56907 12 56923 56929
mp 56919 56921 56930
mp 39 5550 56931
intro 56932
intro 56933
gen 56934
mp 56911 56918 56935
gen 56936
gen 56937
mp 44 56906 56938
intro 56939
+ 136 21
= 56941 0
+ 4364 8
= 56943 0
+ 19671 0
+ 19783 0
= 56946 48652
spec 16163 20 16164
spec 56947 0 56948
= 56943 16
refl 22
law 56951
subst 56950 21 19671 34939 56952
subst 56944 56945 34 56949 56953
= 0 56943
= 30207 48651
spec 16342 8 16343
spec 56956 0 56957
subst 56955 22 23 56958 56952
subst 56942 22 34 56954 56959
gen 56960
gen 56961
gen 56962
mp 38 56940 56963
intro 56964
+ 20 16
+ 159 20
= 0 56967
spec 16342 0 16343
spec 16162 8 56969
refl 29
law 56971
subst 56968 29 56966 56970 56972
= 56941 137
refl 23
law 56975
subst 56974 11 16 19693 56976
subst 56942 56966 29 56973 56977
subst 56944 23 29 56978 56958
gen 56979
gen 56980
gen 56981
mp 33 56965 56982
intro 56983
+ 21 217
+ 20 55559
= 56985 56986
imp 24 56987
all 56988
+ 11 1
+ 8 2
= 56990 56991
ind 24
+ 21 1
= 56994 0
= 21 28
= 0 16225
refl 2
law 56998
subst 56997 2 0 21998 56999
subst 56996 0 2 57000 30249
add0 11
law 57002
subst 56995 11 56991 57001 57003
mp 56992 56993 57004
+ 4364 9
= 57006 0
s 22
s 56943
= 57009 0
s 23
s 56941
= 57012 0
+ 20 12
+ 136 20412
= 57015 137
refl 57014
law 57017
subst 57016 12 55559 55579 57018
= 0 57015
addS 20 11
law 57021
subst 57020 57014 57011 57022 57018
subst 57013 57014 56986 57019 57023
= 57009 217
refl 57008
law 57026
subst 57025 22 23 5550 57027
subst 57010 57011 56986 57024 57028
addS 21 0
law 57030
subst 57007 57008 56986 57029 57031
intro 57032
gen 57033
mp 56989 57005 57034
gen 57035
gen 57036
mp 27 56984 57037
intro 57038
= 55559 50199
imp 17 57040
all 57041
= 2 5
ind 17
= 0 19726
refl 5
law 57046
subst 57045 5 0 52260 57047
subst 37088 0 5 57048 21998
mp 57043 57044 57049
s 16
= 0 50202
spec 14 0 5550
spec 13 8 57053
subst 57052 50199 57051 57054 50230
= 20412 217
refl 12
law 57057
subst 57056 11 16 5550 57058
subst 55572 57051 50199 57055 57059
subst 55783 12 50199 57060 55576
intro 57061
gen 57062
mp 57042 57050 57063
gen 57064
mp 19 57039 57065
intro 57066
+ 9 217
s 55559
= 57068 57069
imp 13 57070
all 57071
+ 217 1
= 57073 21995
ind 13
+ 9 1
= 57076 0
subst 55727 0 2 57000 55749
add0 217
law 57079
subst 57077 217 21995 57078 57080
mp 57074 57075 57081
+ 192 9
= 57083 0
s 10
s 50205
= 57086 0
s 12
s 20412
= 57089 217
refl 57088
law 57091
subst 57090 12 55559 55579 57092
= 57086 217
refl 57085
law 57095
subst 57094 10 12 5550 57096
subst 57087 57088 57069 57093 57097
addS 9 0
law 57099
subst 57084 57085 57069 57098 57100
intro 57101
gen 57102
mp 57072 57082 57103
gen 57104
mp 15 57067 57105
intro 57106
+ 1 217
= 57108 217
imp 6 57109
all 57110
= 54959 1
ind 6
mp 57112 57113 39294
+ 1 9
= 57115 0
s 5
s 19726
= 57118 217
refl 57117
law 57120
subst 57119 5 0 5550 57121
addS 1 0
law 57123
subst 57116 57117 217 57122 57124
intro 57125
gen 57126
mp 57111 57114 57127
mp 7 57107 57128
intro 57129
gen 21998
mp 4 57130 57131"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 17
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 8
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 1
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 8
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 1
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 4
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 10
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 2
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 1
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 4
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 7
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 7
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 11
theorem result26 : part26.passed := by decide +kernel
noncomputable def part27 := take Peanis.Theory.pa part26.rest 6
theorem result27 : part27.passed := by decide +kernel
noncomputable def part28 := take Peanis.Theory.pa part27.rest 7
theorem result28 : part28.passed := by decide +kernel
noncomputable def part29 := take Peanis.Theory.pa part28.rest 3
theorem result29 : part29.passed := by decide +kernel
noncomputable def part30 := take Peanis.Theory.pa part29.rest 4
theorem result30 : part30.passed := by decide +kernel
noncomputable def part31 := take Peanis.Theory.pa part30.rest 2
theorem result31 : part31.passed := by decide +kernel
noncomputable def part32 := take Peanis.Theory.pa part31.rest 2
theorem result32 : part32.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part32.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 17 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 8 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 1 result14
    (link Peanis.Theory.pa target part14.rest 1 result15
    (link Peanis.Theory.pa target part15.rest 8 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 1 result18
    (link Peanis.Theory.pa target part18.rest 4 result19
    (link Peanis.Theory.pa target part19.rest 10 result20
    (link Peanis.Theory.pa target part20.rest 2 result21
    (link Peanis.Theory.pa target part21.rest 1 result22
    (link Peanis.Theory.pa target part22.rest 4 result23
    (link Peanis.Theory.pa target part23.rest 7 result24
    (link Peanis.Theory.pa target part24.rest 7 result25
    (link Peanis.Theory.pa target part25.rest 11 result26
    (link Peanis.Theory.pa target part26.rest 6 result27
    (link Peanis.Theory.pa target part27.rest 7 result28
    (link Peanis.Theory.pa target part28.rest 3 result29
    (link Peanis.Theory.pa target part29.rest 4 result30
    (link Peanis.Theory.pa target part30.rest 2 result31
    (link Peanis.Theory.pa target part31.rest 2 result32 bodyOk)))))))))))))))))))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → (n7 = (n6 * (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → (n7 = (n6 * (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → False) → (n7 = n6))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) :=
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
